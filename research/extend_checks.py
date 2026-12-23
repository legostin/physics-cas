"""Reproduce the full inverse problem and check the limit of the fibre speed bound."""

import argparse
import json
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import extend, extend_lean, lab, workflow
from physics_cas.extend_polynomial import check
from physics_cas.extend_tensor import geometry, hessian
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("scalars", "mass", "wrong", "axes", "even", "edge", "transfer")


def read(key):
    return tomllib.loads((ROOT / f"examples/extend/{key}.toml").read_text())


def sequence(n):
    """Rational exteriors approaching the triple root, with a² -> 4/3 and k -> 0."""
    eps = sp.Rational(1, n)
    c, h = sp.Rational(2, 3) - 2 * eps, sp.Rational(2, 3) - eps
    q = (2 * (c**3 - h**3) - c**2 + h**2) / (c**4 - h**4)
    lam = c * c - 2 * c**3 + q * c**4
    check(0 < lam and 0 < q < sp.Rational(9, 8) and c < h)
    check(1 - 3 * c + 2 * q * c**2 > 0 and 1 - 3 * h + 2 * q * h**2 < 0)
    check(h * h - 2 * h**3 + q * h**4 == lam)
    k = eps
    A = 2 + sp.Rational(4, 3) - 2 * k**2
    U = 4 - sp.Rational(4, 3) - k**2
    low, high = [6 * lam / (q * x**4) for x in (h, c)]
    check(2 < low < high < A and U - A + low > 0)
    rho = (1 - eps) * min(U * t / (A + t) ** 2 for t in (low, high))
    at = (c + h) / 2
    t = 6 * lam / (q * at**4)
    speed = t / (rho * (A - t))
    check(speed > 8)
    return {
        "n": n,
        "q": str(q),
        "lambda": str(lam),
        "tc": str(high),
        "th": str(low),
        "rho": str(rho),
        "speed_squared": str(speed),
    }


def prediction(model):
    # Angular characteristic determinant including electric-magnetic mixing.
    p = model["parameters"]
    A, U, d = map(sp.Rational, (p["A"], p["U"], p["d"]))
    t = sp.Rational(model["interval"]["t"])
    e, b = (A - t) / d, sp.S.One
    D, H = d, U - A + t
    perm = (D * e + b * H) / (e**2 + b**2)
    theta = (b * D - e * H) / (e**2 + b**2)
    results = []
    for action in model["actions"]:
        coef = sp.Rational(action["rho"])
        w = d * d * coef / t
        j = U - coef * (A + t) ** 2 / t
        v = d * (1 - coef * (A + t) / t)
        s = (w * j + perm**2 + (v - theta) ** 2) / (w * perm)
        product = j / w
        check(s * s >= 4 * product and s > 0 and product > 0)
        check(D / (e * w) == sp.Rational(action["fibre_speed_squared"]))
        results.append(
            {
                "angular_sum": str(s),
                "angular_product": str(product),
                "other_fibre_squared": str(H / (b * perm)),
            }
        )
    return results


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/extend.toml")
    results = flow["results"]
    check(results["contrast"] == json.loads((ROOT / "reports/uplift/contrast.json").read_text()))
    reports = {
        k: results[k] for k in ("dynamics", "transfer", "obstruction", "scalars", "mass", "wrong")
    }
    reports.update({k: extend.study(read(k)) for k in ("axes", "even", "edge", "outside")})
    model = reports["dynamics"]["circle"]
    check(model == reports["outside"]["circle"] and model == reports["transfer"]["circle"])
    check(reports["even"]["extension"] == model["even_quartic"])
    check(reports["edge"]["circle"]["status"] == "matter_excluded")
    check(model["parameters"]["d"] == "14" and model["search"]["admitted"] == [["7/5", "1/5"]])
    check(reports["axes"]["extension"]["kernel"] == ["a**2*b**2"])
    limits = [sequence(10**i) for i in range(2, 7)]
    check(sp.Rational(limits[-1]["speed_squared"]) < sp.Rational(8001, 1000))
    extra = {
        "tensor": geometry(),
        "hessian": hessian(),
        "modes": prediction(model),
        "sequence": limits,
    }
    for key, data in reports.items():
        lab.write_file(folder / (key + ".json"), lab.encode(data))
    lab.write_file(folder / "identities.json", lab.encode(extra))
    lab.write_file(folder / "extend.json", lab.encode(flow))
    for key in LEAN:
        src = extend_lean.certificate(reports[key])
        lab.write_file(folder / (key + ".lean"), src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=extend_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
