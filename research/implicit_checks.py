"""Closed interval controls and an independent linear relaxation of every support."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import gcd, prod
from pathlib import Path

from physics_cas import cone, implicit, implicit_lean, lab, workflow
from physics_cas.implicit_models import check
from physics_cas.lean import verify
from physics_cas.relation_lean import RelationProof
from physics_cas.synthesis_lean import THEOREM, _real

from .implicit_inputs import ROOT, galaxies, load, rebuild

LEAN = ("odd", "fields", "threshold")
LOW, HIGH = Q("1.080816"), Q("1.080817")
WITNESS = Q("1.1182")


def strip(rho):
    rows = galaxies(rho)
    values = {}
    for name, x, y in rows:
        xl, xh = map(Q, x)
        yl, yh = map(Q, y)
        values[name] = (max(Q(0), yl * (yl / xh - 1)), yh * (yh / xl - 1))
    l = max(values, key=lambda k: values[k][0])
    h = min(values, key=lambda k: values[k][1])
    return {
        "rho": str(rho),
        "lower": [l, str(values[l][0])],
        "upper": [h, str(values[h][1])],
        "overlap": values[l][0] <= values[h][1],
    }


def all_degrees(proof, rho, exclude):
    rows = galaxies(rho)
    numbering = [2, 7, 10] + ([1, 13] if exclude else [])
    hypotheses = []
    for i in numbering:
        _, x, y = rows[i - 1]
        hypotheses.append("Implicit.Fits p r " + " ".join(map(_real, (*x, *y))) + " a")
    conclusion = "False" if exclude else "p = 1 ∧ r = 1"
    goal = "∀ (p r : ℕ) (a : ℝ), 1 ≤ p → 1 ≤ r → 0 < a →\n    " + " →\n    ".join(
        hypotheses + [conclusion]
    )
    steps = "intro p r a hp hr ha " + " ".join(f"h{i}" for i in numbering)
    steps += (
        "\n  by_cases h : 2 ≤ p\n  · exfalso\n    exact Implicit.tail h hr "
        + "(by norm_num) " * 9
        + "h2 h7"
    )
    steps += (
        "\n  by_cases k : 2 ≤ r\n  · exfalso\n    exact Implicit.tail hp k "
        + "(by norm_num) " * 9
        + "h2 h10"
    )
    if exclude:
        steps += (
            "\n  have ep : p=1 := by omega\n  have er : r=1 := by omega\n  subst p\n  subst r"
            "\n  exact check0 a ha.le (Implicit.simple (by norm_num) (by norm_num) h1)"
            " (Implicit.simple (by norm_num) (by norm_num) h13)"
        )
    else:
        steps += "\n  omega"
    proof.claim(goal, steps)
    return implicit.study(load("all") | {"train": rows})["limits"]["training"]


def threshold():
    # A continuous path along the diagonal joins opposite residual signs.
    def agrees(row, a):
        _, x, y = row
        return "Implicit.Agrees " + " ".join(map(_real, (*x, *y))) + " " + a

    proof = RelationProof()
    left = galaxies(LOW)
    proof.claim(
        "∀ a : ℝ, 0 ≤ a → " + agrees(left[0], "a") + " → " + agrees(left[-2], "a") + " → False",
        "apply Implicit.incompatible <;> norm_num",
    )
    for row in galaxies(HIGH):
        proof.claim(agrees(row, _real(WITNESS)), "apply Implicit.reaches <;> norm_num")
    tails = [all_degrees(proof, LOW, True), all_degrees(proof, HIGH, False)]
    l, h = LOW, HIGH
    for _ in range(32):
        center = (l + h) / 2
        if strip(center)["overlap"]:
            h = center
        else:
            l = center
    check(not strip(l)["overlap"] and strip(h)["overlap"])
    return {
        "certified": [strip(LOW), strip(HIGH)],
        "witness": str(WITNESS),
        "all_degrees": tails,
        "bisected": [strip(l), strip(h)],
    }, implicit_lean.finish(proof)


def supports(d):
    terms = [(i, j) for i in range(d + 1) for j in range(d + 1 - i)]
    for n in (2, 3):
        for combo in combinations(terms, n):
            x, y = zip(*combo, strict=True)
            if min(x) or min(y) or not max(x) or not max(y):
                continue
            if n == 2 and gcd(*x, *y) != 1:
                continue
            for isolated in combo if n == 3 else combo[:1]:
                yield isolated, tuple(t for t in combo if t != isolated)


def independent_boxes(p, rows):
    # Here c,d are independent nonnegative variables, with a third
    # variable bounded by both. No projection to theta is used.
    vertices = [list(product(*((b.lo, b.hi) for b in row))) for row in rows.values()]

    def column(ij):
        result = []
        for vs in vertices:
            values = [prod(x**k for x, k in zip(v, ij, strict=True)) for v in vs]
            result.extend((min(values), -max(values)))
        return result

    cache = {}
    kept = []
    total = 0
    for key, (lhs, rhs) in enumerate(supports(p.degree)):
        total += 1
        powers = [(i - lhs[0], j - lhs[1]) for i, j in rhs]
        for ij in powers:
            if ij not in cache:
                cache[ij] = column(ij)
        u, v = cache[powers[0]], cache[powers[-1]]
        result = cone.maximize(
            (u + [-1, 0], v + [0, -1], [0] * len(u) + [1, 1]),
            [1, -1] * len(vertices) + [0, 0],
            [0, 0, 1],
        )
        if result.feasible and result.value > 0:
            kept.append(str(key))
    return {"tested": total, "possible": kept}


def crosscheck(cases):
    out = {}
    for name in ("odd", "fields"):
        r = cases[name]
        p, _ = implicit.prepare(r["input"])
        train = independent_boxes(p, p.train)
        allrows = independent_boxes(p, p.train | p.opened)
        check(train["tested"] == sum(r["catalog"].values()))
        check(allrows["possible"] == r["validation"]["joint"])
        extra = set(train["possible"]) - set(r["models"])
        check(set(r["models"]) <= set(train["possible"]))
        check(extra == ({"167"} if name == "fields" else set()))
        out[name] = {"training": train, "full": allrows}
    p, _ = implicit.prepare(cases["fields"]["input"])
    law = list(p.library)[167]
    check(law.describe(p.names)["law"] == "w*z = c1 + c2*w^2*z^2")
    spans = [x * y for x, y in p.train.values()]
    check(all(a.hi < b.lo for a, b in pairwise(spans)))
    out["quadratic"] = [v.show() for v in spans]
    # A+B*x = y²/x. The lower line for b07 has to lie below both ceilings.
    bins = {k: (list(map(Q, x)), list(map(Q, y))) for k, x, y in galaxies()}
    x2, y2 = (pair[j] for pair, j in zip(bins["b02"], [0, 1], strict=True))
    x7, y7 = (pair[j] for pair, j in zip(bins["b07"], [1, 0], strict=True))
    x13, y13 = (pair[j] for pair, j in zip(bins["b13"], [0, 1], strict=True))
    lower = (y7**2 / x7 - y2**2 / x2) / (x7 - x2)
    upper = (y13**2 / x13 - y7**2 / x7) / (x13 - x7)
    check(x2 < x7 < x13 and lower > upper)
    out["conflict"] = {
        "lower": str(lower),
        "upper": str(upper),
        "lines": [[str(y * y / x), str(x)] for x, y in ((x2, y2), (x7, y7), (x13, y13))],
    }
    return out


def sensitivity():
    out = {}
    for degree, rho in (
        (3, "1.07"),
        (3, "1.08"),
        (3, "1.081"),
        (3, "1.09"),
        (4, "1.08"),
        (5, "1.08"),
    ):
        spec = load("all") | {"degree": degree, "train": galaxies(Q(rho))}
        r = implicit.study(spec)
        out[f"{degree}/{rho}"] = {"tested": sum(r["catalog"].values()), "models": r["models"]}
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("destination", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    rebuild()
    out = args.destination
    out.mkdir(exist_ok=True, parents=True)

    def save(name, obj):
        lab.write_file(out / (name + ".json"), lab.encode(obj))

    run = workflow.run(ROOT / "examples/workflow/implicit.toml")
    save("implicit", run)
    cases = run["results"]
    for name, case in cases.items():
        if name != "geometry":
            save(name, case)
    limits, proof = threshold()
    save("threshold", limits)
    save("sensitivity", sensitivity())
    save("controls", crosscheck(cases))
    for name in LEAN:
        src = proof if name == "threshold" else implicit_lean.certificate(cases[name])
        if args.verify:
            verify(src, theorem=THEOREM, also=implicit_lean.LEMMAS)
        lab.write_file(out / (name + ".lean"), src)
        print("Verified" if args.verify else "Generated", name, flush=True)


if __name__ == "__main__":
    main()
