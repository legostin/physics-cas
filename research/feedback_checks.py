"""Study 036. Spatial derivatives, intervention controls and the recovered lab flow."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import feedback, lab
from physics_cas.feedback_models import check
from physics_cas.feedback_time import product
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .feedback_inputs import CHARGE, EXAMPLES, R0, STEPS, axial, cases, rebuild, reveal

LEAN = ("source", "both", "exact", "echo")


def spatial():
    r = sp.Symbol("r")
    f = 1 - 2 / r + CHARGE**2 / r**2
    h = f / r**3
    h0 = h.subs(r, R0)
    d = (6 * r - 6 + 4 * CHARGE**2 / r) * h / h0
    check(h0 == sp.Rational(100, 6561))
    check(d.subs(r, R0) == sp.Rational(129, 16))
    op = [sp.factor(u.subs(r, R0)) for u in (f**2 / h0, f * f.diff(r) / h0)]
    check(list(map(str, op)) == cases()["echo"]["spatial"]["operator"])
    curv = sp.factor((f * (f * d.diff(r)).diff(r) / h0).subs(r, R0))
    check(curv == sp.Rational(-7461, 512))
    raw = d.subs(r, R0) ** 2 + sp.Rational(81, 16) - curv
    check(raw == sp.Rational(43335, 512))
    l, h = R0 - max(STEPS), R0 + max(STEPS)
    roots = []
    for order, limit in [(3, 80), (4, 165)]:
        for sign in (-1, 1):
            eq = sp.cancel(limit + sign * d.diff(r, order))
            numerator, denominator = eq.as_numer_denom()
            check(eq.subs(r, R0) > 0)
            for poly in (numerator, denominator):
                n = sp.Poly(poly, r).count_roots(l, h)
                check(n == 0)
                roots.append(int(n))
    return {
        "h0": str(h0),
        "D": str(sp.factor(d)),
        "domain": [str(l), str(h)],
        "root_counts": roots,
        "curvature": str(curv),
        "fourth": str(raw),
        "without_correction": str(raw - d.subs(r, R0) ** 2),
    }


def ratio(r):
    # M=1, ell=2. This ratio survives separate nonzero constant rescalings of the fields.
    def entry(key):
        return tuple(map(Q, r["entries"][f"A[{key}]"]["range"]))

    b, c = entry("E,G"), entry("G,E")
    a, d = entry("E,E"), entry("G,G")
    check(a[0] > d[1] and min(*b, *c) > 0)
    l, h = product(b, c)
    return [str(Q(9, 4) * l / (a[1] - d[0]) ** 2), str(Q(9, 4) * h / (a[0] - d[1]) ** 2)]


def modes(r, experiment):
    x, y, u, v = experiment.flow.state.variables
    a, b = sp.symbols("a b")
    i, j = experiment.integrals
    result = []
    for mode in r["modes"]["rational"]:
        l, h = map(int, mode["coordinate"])
        energy = (l * u + h * v) ** 2 + sp.Rational(mode["rate"]) * (l * x + h * y) ** 2
        defect = sp.Poly(a * i + b * j - energy, x, y, u, v)
        weights = sp.solve(defect.coeffs(), (a, b))
        check(sp.expand(defect.as_expr().subs(weights)) == 0)
        result.append(
            {
                "coordinate": mode["coordinate"],
                "energy": str(energy),
                "invariants": [str(weights[a]), str(weights[b])],
            }
        )
    check(len(result) == 2)
    return result


def controls(results, flow):
    source = results["source"]
    single = results["single"]
    both = results["both"]
    exact = results["exact"]
    choice = source["plan"]
    check(choice["selected"] == ["crossE", "crossG"] and choice["diameter"] == "3/500")
    check(feedback.observe(source, reveal(axial(), choice["selected"])) == both)
    check(feedback.observe(source, reveal(axial(), ["crossE"])) == single)
    check(feedback.observe(single, reveal(axial(), ["crossG"])) == both)
    check(single["plan"]["selected"] == ["crossG"])
    graph_counts = [sum(g["possible"] for g in r["graphs"]) for r in [source, single, both, exact]]
    check(graph_counts == [4, 2, 1, 1])
    for r in (source, single, both, exact):
        check("conflict" not in r["symmetric"]["fit"])
        cert = r["forecasts"][0]["invariant"]
        check(cert["space"][0]["coordinates"] == ["-237/16"])
    check(single["necessary"] == ["A[E,G]"])
    check(both["necessary"] == ["A[E,G]", "A[G,E]"])
    check(both["entries"]["A[E,G]"]["range"] == ["2247/1000", "2253/1000"])
    check(both["entries"]["A[G,E]"]["range"] == ["2249/1000", "2251/1000"])
    for j in (1, 2):
        pred = both["forecasts"][j]
        check(pred["onset"]["status"] == "forced" and pred["onset"]["order"] == 2)
        a, b = map(Q, pred["range"])
        c, d = map(Q, exact["forecasts"][j]["range"])
        check(a <= c <= d <= b < 0 and not pred["invariant"])
    check(ratio(exact) == [str(CHARGE**2)] * 2)
    check(Q(ratio(both)[0]) < CHARGE**2 < Q(ratio(both)[1]))
    # A rescaled sensor basis changes individual couplings while preserving their product.
    matrix = sp.Matrix(
        [[sp.Rational(225, 16), sp.Rational(9, 4)], [sp.Rational(9, 4), sp.Rational(129, 16)]]
    )
    rotate = sp.Matrix([[3, -1], [1, 3]])
    check(rotate.inv() * matrix * rotate == sp.diag(sp.Rational(237, 16), sp.Rational(117, 16)))
    check(results["mediated"]["necessary"] == ["A[E,Z]", "A[G,Z]", "A[Z,E]", "A[Z,G]"])
    check(Q(results["mediated"]["forecasts"][0]["range"][0]) > 0)
    check(
        results["mediated"]["forecasts"][0]["onset"]
        == {"status": "forced", "order": 4, "derivative": ["1", "1"]}
    )
    blind = results["blind"]
    check(blind["echo"]["best"] == "1/16")
    h, l, u, _ = next(
        row for row in results["echo"]["input"]["spatial"]["samples"] if row[1] != "?"
    )
    check(feedback.observe(blind, [h + "=" + l + "," + u]) == results["echo"])
    lo, hi = map(Q, results["echo"]["echo"]["range"])
    check(0 < lo < Q(81, 16) < hi and results["coarse"]["echo"]["sign"] == "unresolved")
    return {
        "spatial": spatial(),
        "squared_charge": {"both": ratio(both), "exact": ratio(exact)},
        "graph_counts": graph_counts,
        "modes": modes(exact, flow),
    }


def main(out, lean):
    rebuild()
    results = {}
    for name in cases():
        s = tomllib.loads((EXAMPLES / f"{name}.toml").read_text())
        path = out / f"{name}.json"
        lab.write_file(path, lab.encode(feedback.study(s)))
        results[name] = feedback.audit(feedback.replay(path))
        if name in LEAN:
            src = feedback.certificate(results[name])
            if lean:
                print(
                    "LEAN_VERIFIED",
                    name,
                    verify(src, theorem=THEOREM, also=feedback.LEMMAS),
                    flush=True,
                )
            lab.write_file(out / f"{name}.lean", src)
    text = feedback.flow_source(results["exact"])
    flow = lab.experiment(tomllib.loads(text))
    lab.write_file(out / "free.toml", text)
    lab.write_file(out / "free.json", lab.encode(flow.report))
    proof = flow.certificate()
    if lean:
        print("LEAN_VERIFIED free", verify(proof), flush=True)
    lab.write_file(out / "free.lean", proof)
    lab.write_file(out / "controls.json", lab.encode(controls(results, flow)))
    print("FEEDBACK_CHECKS_OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.out, args.verify)
