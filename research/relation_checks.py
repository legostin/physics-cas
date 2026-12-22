"""Study 027. Reconstruct the profiles and independently test explicit laws."""

import argparse
import tomllib
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import sympy as sp

from physics_cas import exchange, relation_audit
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from research.relation_inputs import source

ROOT = Path(__file__).resolve().parents[1]
CASES = ("pair", "recover", "monopole", "conformal")
LEMMAS = tuple(
    "ScaleLaw." + k
    for k in ("unique", "undo", "positiveStep", "segment", "obstruction", "secant", "cap")
)


def check(v):
    if not v:
        raise ValueError("Не прошла независимая проверка 027")


def experiment(name):
    text = (ROOT / f"examples/relations/{name}.toml").read_text()
    if name in ("monopole", "conformal"):
        check(text == source(name))
    return tomllib.loads(text)


def stages(out):
    def passed(trials):
        check(all(t["status"] in ("EXCLUDED", "WITNESS") for t in trials.values()))
        return sorted(k for k, t in trials.items() if t["status"] == "WITNESS")

    return {
        "train": passed({k: v["train"] for k, v in out["programs"].items()}),
        "joint": passed({k: v["joint"] for k, v in out["programs"].items() if "joint" in v}),
        "challenge": passed(out["challenge"]),
        **{
            name: passed({k: v["refit"] for k, v in trial.items()})
            for name, trial in out["replications"].items()
        },
    }


def _inverse(spec, out):
    # Apply (1+x d/dx / 3) by symbolic differentiation before rescaling.
    x = sp.Symbol("x")
    family = "S1/2 T3"
    results = []
    for case in out["analytic"][family]:
        if case["failed"]:
            continue
        k = case["template"]
        data = [(sp.Rational(w), sp.Rational(m)) for w, m in spec["poles"][k]]
        a = sum(w / (1 + x / m**2) for w, m in data) / sum(w for w, _ in data)
        f = sp.cancel((a + x * a.diff(x) / 3).subs(x, 2 * x))
        check(sp.cancel(sp.diff(x**3 * a, x) - 3 * x**2 * f.subs(x, x / 2)) == 0)

        def sample(v, f=f):
            return -f.diff(x).subs(x, 0) if v == "slope" else f.subs(x, sp.Rational(v))

        readings = [sample(r[1]) for r in spec["readings"] if r[0] == "F"]
        check(list(map(str, readings)) == case["predictions"][:7])
        radius = 6 * sp.Rational(1973269804, 10**10) ** 2 * readings[-1]
        check(sp.Rational(431, 1000) < radius < sp.Rational(446, 1000))
        tests = [sample(z) for z in ("7/20", "7/10")]
        for key, failed in (("both", [0, 1]), ("double", [])):
            v = next(t for t in out["replications"][key][family]["frozen"] if t["template"] == k)
            check(v["predictions"] == list(map(str, tests)) and v["failed"] == failed)
        results.append(
            {
                "template": k,
                "radius_squared": str(radius),
                "jlab": list(map(str, readings[:-1])),
                "desy": list(map(str, tests)),
            }
        )
    check([t["template"] for t in results] == [1, 5])
    return results


def controls(reports):
    # The polynomial weights in the synthetic inverse can also be found
    # directly from A=1/(1+x) by differentiating twice.
    x = sp.Symbol("x")
    a = 1 / (1 + x)
    f = sp.cancel(sp.diff(x**2 * sp.diff(x * a, x), x) / (2 * x))
    check(sp.cancel(f - 1 / (1 + x) ** 3) == 0)
    synth = reports["recover"]
    for key in ("readings", "holdout"):
        for c, v, lo, hi in synth["input"]["relations"][key]:
            p = f if c == "F" else a
            value = -p.diff(x).subs(x, 0) if v == "slope" else p.subs(x, sp.Rational(v))
            check(value == sp.Rational(lo) == sp.Rational(hi))
    check(synth["relations"]["remaining"] == ["T1 T2"])
    series = {}
    for key in ("monopole", "conformal"):
        spec = reports[key]["input"]["relations"]
        trials = spec["replications"]

        def side(err):
            return Q(isqrt(100 * (23**2 + err**2) - 1) + 1, 10000)

        lo, hi = Q(473, 1000) - side(34), Q(473, 1000) + side(38)
        check(
            [lo, hi]
            == list(map(Q, trials["desy070"][0][2:]))
            == list(map(Q, trials["both"][1][2:]))
        )
        check([Q(609, 1000), Q(655, 1000)] == list(map(Q, trials["both"][0][2:])))
        for r, d, c in zip(trials["both"], trials["double"], (632, 473), strict=True):
            check(r[:2] == d[:2] and [2 * Q(a) - Q(c, 1000) for a in r[2:]] == list(map(Q, d[2:])))
        series[key] = stages(reports[key]["relations"])
    mono = reports["monopole"]
    return {"cases": series, "analytic": _inverse(mono["input"]["relations"], mono["relations"])}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reports = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        reports[name] = relation_audit.verify(run.report)
        src = run.certificate()
        if args.verify:
            verify(
                src + "".join(f"#print axioms {k}\n" for k in LEMMAS), theorem=THEOREM, also=LEMMAS
            )
        write_file(args.output / f"{name}.json", encode(run.report))
        write_file(args.output / f"{name}.lean", src)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
