"""Independent characteristic, weak-field and inverse-family checks for study 053."""

import argparse
import json
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import atlas, atlas_lean, causality, lab, workflow
from physics_cas.atlas_completion import omega
from physics_cas.atlas_optics import response
from physics_cas.causality_symbol import check, strings
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("first", "inferred", "wrong", "common", "spectrum", "one")


def read(k):
    return tomllib.loads((ROOT / f"examples/atlas/{k}.toml").read_text())


def wedge():
    """Independent 2 by 2 real test on the duality-reduced charge plane."""
    a, b, g, k = sp.symbols("a b g k")
    x = sp.Matrix([a, b])
    S = sp.diag(1 - k * (a * a - g * b * b), 1 - k * (b * b - g * a * a))
    C = 2 * k * sp.Matrix([[a * a, -g * a * b], [-g * a * b, b * b]])
    W = S - C
    T = W + (C * x) * (C * x).T / x.dot(C * x)
    vec = sp.Matrix([-b, a])
    h = (1 - g * g) * a * a * b * b / (a**4 - 2 * g * a * a * b * b + b**4)
    check(all(sp.cancel(v) == 0 for v in S - T - 2 * k * h * vec * vec.T))
    check(all(sp.cancel(v) == 0 for v in T * x - S * x))
    # The correction to the weak field limit is positive semidefinite.
    weak = (S.inv() - T).applyfunc(lambda v: sp.cancel(v / (2 * k)).subs(k, 0))
    check(sp.cancel(weak.det() - (2 * a * a * b * b - g * (a**4 + b**4))) == 0)
    error = sp.diag(*((1 - v) ** 2 / v for v in S.diagonal()))
    check(all(sp.cancel(v) == 0 for v in S.inv() - T - 2 * k * weak - error))
    opts = {a: 1, k: sp.Rational(1, 10), g: sp.S.Half}
    gap = (S.inv() - T).subs(opts).applyfunc(sp.factor)
    boundary = sp.Poly(sp.factor(gap.det()).as_numer_denom()[0], b)
    check(boundary.count_roots(0, 1) == 1)
    b1 = boundary.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**12))[0][0]
    for f in (gap[0, 0], W[0, 0].subs(opts), W.det().subs(opts), *S.subs(opts).diagonal()):
        p, q = sp.cancel(f).as_numer_denom()
        check(f.subs(b, 0) > 0 and sp.Poly(p * q, b).count_roots(0, 1) == 0)
    check(gap.det().subs(b, 0) < 0 < gap.det().subs(b, 1))
    return {
        "weak_determinant": str(sp.factor(weak.det())),
        "gap": str(sp.factor(gap.det())),
        "root": strings(b1),
        "second_projection": str(sp.factor(gap[1, 1])),
    }


def invariant_example(w):
    """A polynomial in pair invariants realizing the complete required jet at one state."""
    s = sp.Rational(9, 10)
    u = sp.Rational(7, 10)
    real = "(a1^2+a2^2+a3^2-a12^2-a13^2-a23^2-81/100)/2"
    imag = "a1*a23-a2*a13+a3*a12"
    cross = "a1*b1+a2*b2+a3*b3-a12*b12-a13*b13-a23*b23"
    phase = "a1*b23-a2*b13+a3*b12+b1*a23-b2*a13+b3*a12"
    terms = [
        "17/40",
        f"({real})/({s})",
        f"({1 / u - 1 / s})*(({real})/({s}))^2/2",
        f"({1 / s - s})*(({imag})/({s}))^2/2",
        f"(b1^2+b2^2+b3^2-b12^2-b13^2-b23^2)/(2*({w}))",
        f"({1 / s - 1 / w})*(({cross})/({s}))^2/2",
        f"({1 / w - s})*(({phase})/({s}))^2/2",
    ]
    spec = {
        "dimension": 3,
        "fields": ["a", "b"],
        "aligned": True,
        "density": terms,
        "point": {"a1": "9/10"},
        "normals": {"angle": ["0", "1", "0"], "tilt": ["3/5", "0", "4/5"]},
    }
    sys, _ = causality.build(spec)
    check(sys.hessian == response(sp.diag(u, s, s, s), sp.diag(s, w, 1 / s, 1 / w)).hessian)
    return causality.study(spec)


def coexistence():
    """Two smooth choices over the same open four-charge region."""
    d, f, b, g, s, w = sp.symbols("d f b g s w")
    x = sp.Matrix([d, f, b, g])
    y = sp.Matrix([-f, d, g, -b])
    J = omega(2)
    P = sp.Matrix.hstack(x, J * x, y, J * y)
    check((P.T * P).applyfunc(sp.expand) == sp.eye(4) * x.dot(x))
    check((P.T * J * P).applyfunc(sp.expand) == -sp.diag(omega(1), omega(1)) * x.dot(x))
    block = sp.diag(s, 1 / s, w, 1 / w)
    form = sp.diag(omega(1), omega(1))
    check(block * form * block == form)
    G = sp.diag(3 * s - 2, s, s, s)
    return {"squared": strings((block.inv() * G).diagonal())}


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/atlas.toml")
    results = flow["results"]
    check(results["seed"] == json.loads((ROOT / "reports/causality/recover.json").read_text()))
    reports = {k: results[k] for k in ("first", "inferred", "check", "optics", "wrong", "common")}
    reports.update({k: atlas.study(read(k)) for k in ("one", "three", "spectrum", "incompatible")})
    check(reports["inferred"]["law"]["energy"] == reports["common"]["law"]["energy"])
    check(
        reports["first"]["law"]["next_charges"]
        == [read("complete")["train"][k]["charges"] for k in ("both", "second")]
    )
    check(
        results["prediction"]["radial"]
        == causality.study({"radial": {"lapse": read("test")["tests"]["new"]["lapse"]}})["radial"]
    )
    check(
        all(
            reports["common"]["points"][k] == reports["optics"]["points"][k]
            for k in ("single", "equal")
        )
    )
    region = wedge()
    a, b = map(sp.Rational, region["root"])
    c, d = map(sp.Rational, reports["optics"]["paths"]["ratio"]["points"][1]["at"])
    check(max(a, c) <= min(b, d))
    details = {"wedge": region, "ambiguity": coexistence()}
    for name, w in (("fast", sp.Rational(9, 10)), ("slow", sp.S.One)):
        item = invariant_example(w)
        speeds = [row for row in item["modes"]["angle"]["real"] if sp.Rational(row[1]) > 0]
        responses = reports["spectrum"]["points"]["fixed"]["responses"]
        check(any(s["positive_speeds"] == speeds for s in responses))
        lab.write_file(folder / (name + ".json"), lab.encode(item))
    for key, data in reports.items():
        lab.write_file(folder / (key + ".json"), lab.encode(data))
    lab.write_file(folder / "identities.json", lab.encode(details))
    lab.write_file(folder / "atlas.json", lab.encode(flow))
    for key in LEAN:
        src = atlas_lean.certificate(reports[key])
        lab.write_file(folder / (key + ".lean"), src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=atlas_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
