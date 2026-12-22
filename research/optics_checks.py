"""Independent ratio elimination, exponent witnesses and a real-data sensitivity test."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from physics_cas import field, lab, optics, workflow
from physics_cas.constitutive import diagonal
from physics_cas.drive_models import check
from physics_cas.field_lean import THEOREM as FIELD
from physics_cas.lean import verify
from physics_cas.optics_lean import LEMMAS, certificate, example
from physics_cas.optics_models import TENSOR, model
from physics_cas.products import Log
from physics_cas.synthesis_lean import THEOREM

from .optics_inputs import ROOT, SHORT, rebuild

LEAN = ("common", "blind", "injection")


def compare_ratios(p):
    # Eliminate the scalar normalization and all latent factors directly.
    groups = {name: [] for name in ("common", "electric", "magnetic")}
    for case in p.cases:
        a, b, c = (r.outer for r in case if r.name != "s")
        for key, interval in (
            ("common", (Log(a[0] * c[0] / b[1] ** 2, 3), Log(a[1] * c[1] / b[0] ** 2, 3))),
            ("electric", (Log(a[0] * c[0]), Log(a[1] * c[1]))),
            ("magnetic", (Log(1 / b[1]), Log(1 / b[0]))),
        ):
            groups[key].append(interval)
    # For any ratio t in a true interval, a common dilation of the three
    # slownesses and a compensating lapse can set the absolute scale freely.
    gaps = []
    for first, second in combinations(groups, 2):
        for (a, b), (c, d) in product(groups[first], groups[second]):
            gaps.append(max(c - b, a - d) / 4)
    check(len(gaps) == 192 and min(gaps) > Log(Q(101, 100)))
    return {
        "branches": {k: [[a.show(), b.show()] for a, b in v] for k, v in groups.items()},
        "comparisons": len(gaps),
        "threshold": min(gaps).show(),
    }


def vacuum():
    E = sp.symbols("ex ey ez")
    M = sp.symbols("mx my mz")
    x, y, B = sp.symbols("c1 c2 B")
    F = sum(z * z for z in E) - sum(z * z for z in M)
    G = sum(a * b for a, b in zip(E, M, strict=True))
    light = diagonal(F / 2 + x * F**2 + y * G**2, E, M, dict.fromkeys(E + M, 0) | {M[1]: B})
    slopes = {
        k: sp.expand(sp.diff(light[k], B, 2).subs(B, 0) / 2) for k in ("Nxy", "Nxz", "Yxy", "Yxz")
    }
    check(slopes["Nxy"] == y and slopes["Nxz"] == 4 * x)
    constraint = slopes["Nxy"] - slopes["Nxz"]
    jac = sp.Matrix([constraint]).jacobian([x, y])
    check(jac.rank() == 1 and jac * sp.Matrix([1, 4]) == sp.zeros(1, 1))
    check(sp.Matrix([constraint, slopes["Nxz"]]).jacobian([x, y]).rank() == 2)
    # PVLAS 2020 review, abstract and Eq. (45). Reproduce the first-order
    # interpretation of the quoted interval only, without likelihood claims.
    lo, hi = [v * Q(1, 10**23) / Q(5, 2) ** 2 for v in (-5, 29)]
    return {
        "source": "https://arxiv.org/abs/2005.12913",
        "field_T": "5/2",
        "delta_n_units_1e-23": [12, 17],
        "coefficient_of_B2": {k: str(v) for k, v in slopes.items()},
        "difference": str(constraint),
        "interval_per_T2": [str(lo), str(hi)],
        "null_direction": [1, 4],
        "rank_with_perpendicular": 2,
    }


def independent(r, values, exponents):
    # Direct rational comparison on squared quantities without the log LP.
    a, x, y, z, h = values
    factors = {t: h**v for t, v in zip(TENSOR, exponents, strict=True)}
    n = dict(zip("xyz", (x, y, z), strict=True))
    eps = {i: x * y * z / n[i] ** 2 * factors["e" + i] for i in n}
    mu = {i: x * y * z / n[i] ** 2 * factors["m" + i] for i in n}
    for row in r:
        tag = row.name
        if tag.startswith("ratio"):
            i, j = tag[-2:]
            k = "xyz".replace(i, "").replace(j, "")
            val = eps[j] * mu[k] / n[i] ** 2
        elif tag == "s":
            val = (a * a * y * z) ** 2
        elif tag == "zzfirst":
            val = x * x
        elif tag == "zzsecond":
            val = eps["y"] * mu["x"]
        else:
            i, j = tag
            k = "xyz".replace(i, "").replace(j, "")
            val = eps[j] / mu[k]
        check(row.inner[0] ** 2 <= val <= row.inner[1] ** 2)


def validate(reports):
    r = reports["plan"]
    plan = r["plan"]
    check(r["training"]["models"]["metric"]["identities"] == [{"xy": 1, "yz": 1, "zx": 1}])
    check(plan["selected"] == ["nxs", "nzy"] and plan["separated"] == 3)
    check(len(plan["trials"]) == 22 and sum(v["separated"] == 3 for v in plan["trials"]) == 4)
    check(all(t["overlap"] == 3 for t in plan["trials"] if len(t["points"]) < 2))
    check(reports["noisy"]["plan"]["selected"] == [])
    for name in ("common", "electric", "magnetic"):
        o = reports[name]
        check(o["plan"] == plan and o["training"] == r["training"])
        check(
            o["validation"]["remaining"] == [name]
            and o["validation"]["models"][name]["status"] == "compatible"
        )
    b = reports["blind"]
    study = b["discovery"]
    check(
        study["directions"] == 7448 and sum(study["eliminated"]) == 7447 and study["viable"] == [3]
    )
    ext = study["rigidity"]
    check(ext["through"] == 90 and ext["ray"] == [1, 1, 1, -1, -1, -1])
    p = optics.read(b["input"])
    rows = p.cases[3]
    independent(rows, tuple(map(Q, ("1", "5/4", "3/2", "1", "6/5"))), ext["ray"])
    d = ext["rival"]["exponents"]
    check([d[k] for k in TENSOR] == [91, 91, 91, -91, -91, -90])
    independent(rows, SHORT, [d[k] for k in TENSOR])
    for n in ("metric", "common"):
        check(reports["pvlas"]["training"]["models"][n]["status"] == "compatible")
        check(reports["injection"]["training"]["models"][n]["status"] == "excluded")
    check(reports["injection"]["training"]["models"]["diagonal"]["status"] == "compatible")
    rival = model(["cell"], ("rival",), {"rival": d}, [])
    proof = example(rival.rows(rows, True), SHORT)
    return {
        "ratios": compare_ratios(optics.read(r["input"])),
        "short_rival": list(map(str, SHORT)),
        "vacuum": vacuum(),
    }, proof


def main(out, lean):
    studies, _ = rebuild()
    reports = {}

    def save(name, item):
        lab.write_file(out / (name + ".json"), lab.encode(item))

    for name, spec in studies.items():
        save(name, optics.study(spec))
        reports[name] = optics.replay(out / (name + ".json"))
    controls, rival = validate(reports)
    save("controls", controls)
    wf = workflow.run(ROOT / "workflow/optics.toml")
    save("optics", wf)
    for name in ("plan", "blind", "electric", "magnetic", "opened"):
        check(
            lab.encode(wf["results"][name])
            == lab.encode(reports["common" if name == "opened" else name])
        )
    save("fields", wf["results"]["fields"])
    proofs = {name: certificate(reports[name]) for name in LEAN}
    proofs.update(rival=rival, fields=field.replay(out / "fields.json").certificate())
    for name, src in proofs.items():
        if lean:
            result = (
                verify(src, theorem=FIELD)
                if name == "fields"
                else verify(src, theorem=THEOREM, also=LEMMAS)
            )
            print("LEAN_VERIFIED", name, result, flush=True)
        lab.write_file(out / (name + ".lean"), src)
    print("OPTICS_CHECKS_OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.out, args.verify)
