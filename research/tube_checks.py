"""Independent tensor and data checks for the cylindrical reconstruction."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import (
    curved,
    curved_lean,
    lab,
    tube,
    tube_lean,
    tube_reduction,
    workflow,
)
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.tube_models import T, Y, check, coefficients, profile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("mixed", "noisyMixed", "cubic")
FIELDS = ("reduction", "familyB", "familyE")


def controls(cases):
    check(cases["baseline"]["fit"]["parameters"] == {"a": "B**2/8", "b": "0", "c": "0"})
    # A separate derivation in the r chart for the synthetic observations.
    r = sp.Symbol("r")
    u = 1 + r**2 + r**2 / (1 + r**2)
    for kind, y, value in cases["plan"]["input"]["data"]:
        z = sp.Rational(y)
        check(kind == "lapse" and u.subs(r, sp.sqrt(z / (1 - z))) == sp.Rational(value))
    a = cases["plan"]["alternative"]
    g = profile(list(map(Q, a["coefficients"])))
    f = 1 + T
    for y in (Q(1, 5), Q(4, 5)):
        check(all((f - g).diff(Y, j).subs(Y, y) == 0 for j in range(3)))
    target = Q(a["at"])
    check(all((f - g).diff(Y, j).subs(Y, target) == 0 for j in range(2)))
    first, second = coefficients(f), coefficients(g)
    check((first[2] - second[2]).subs(Y, target) == 0)
    check(first[1].subs(Y, target) == sp.Rational(32, 15))
    check(second[1].subs(Y, target) == sp.Rational(a["magnetic"]) != sp.Rational(32, 15))

    # A negative control with exactly the same metric and potential.
    wrong = tube.export(cases["plan"], {"sector": "magnetic"})
    wrong["theory"]["gauge"] = "1"
    rejected = curved.experiment(wrong).report
    check(rejected["status"] == "FAILED_IDENTITIES")
    keys = rejected["residuals"]
    check("scalar" in keys and "maxwell(p)" in keys and "metric(t,t)" in keys)

    # Test a second, asymmetric action in the independent tensor engine.
    other = curved.experiment(tube.export(cases["cubic"], {"sector": "magnetic"})).report
    check(other["status"] == "SYMBOLIC" and other["checked_components"] == 21)
    return rejected, other


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("destination", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    out = args.destination
    out.mkdir(exist_ok=True, parents=True)

    def save(name, report):
        lab.write_file(out / (name + ".json"), lab.encode(report))

    run = workflow.run(ROOT / "examples/workflow/tube.toml")
    save("tube", run)
    cases = run["results"]
    for name in ("plan", "mixed", "noisyMixed", "cubic", "familyB", "familyE"):
        save(name, cases[name])
    rejected, other = controls(cases)
    save("wrong", rejected)
    save("asymmetric", other)
    result, source = tube_reduction.derive()
    check(result["components"] == 21)
    save("reduction", result)
    for name in (*LEAN, *FIELDS):
        if name in LEAN:
            src = tube_lean.certificate(cases[name])
        elif name == "reduction":
            src = source
        else:
            run = curved.experiment(cases[name]["input"])
            check(lab.encode(run.report) == lab.encode(cases[name]))
            src = run.certificate()
        if args.verify:
            if name in LEAN:
                verify(src, theorem=THEOREM, also=tube_lean.LEMMAS)
            else:
                verify(src, theorem=curved_lean.THEOREM)
        lab.write_file(out / (name + ".lean"), src)
        print(name, "verified" if args.verify else "generated", flush=True)


if __name__ == "__main__":
    main()
