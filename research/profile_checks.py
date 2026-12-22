"""Study 034. Holdout invariance, transfer, and direct two-row cross-check."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, profile, resolve
from physics_cas.lean import verify
from physics_cas.profile_models import check, read
from physics_cas.synthesis_lean import THEOREM

from .profile_examples import rebuild, signal
from .profile_inputs import EXAMPLES, ROOT

CASES = ("scalar", "blind", "eso", "ngc")
OPEN = ["r128=406432701/125000,511616301/125000,732021/200"]


def controls(cases):
    blind = cases["blind"]
    eso = cases["eso"]
    check(profile.observe(blind, OPEN) == eso)
    for k, m in eso["models"].items():
        original = blind["models"][k]
        check(original["train"] == m["train"])
        check(original["predictions"][0]["limits"] == m["predictions"][0]["limits"])
        check(m["compatible"] == (k != "2"))
    scalar = cases["scalar"]
    prior = resolve.replay(ROOT / "reports/resolve/pair.json")

    def span(local):
        return local["effects"]["composition"]["prior"]["range"]

    check(span(scalar["sources"]["u4"]) == span(prior))
    for i in range(1, 6):
        a, b = map(Q, span(scalar["sources"][f"u{i}"]))
        check(a <= signal(Q(i, 20)) <= b)
    for k, m in scalar["models"].items():
        active = k in ("1", "rising")
        check(m["active"] == active and m["compatible"] == active)
        if active:
            a, b = map(Q, m["predictions"][0]["range"])
            check(a <= signal(Q(3, 20)) <= b)
    ngc = cases["ngc"]
    test = ngc["models"]["2"]["train"]
    check(ngc["models"]["3"]["active"] and test["support"] == ["r989", "r1007"])
    # Independent calculation. The inner upper endpoint must be above
    # the chord from the origin to the outer lower endpoint.
    p = read(ngc["input"])
    check(p.names == ("disk", "gas"))
    i, j = [r for r in p.data if r.name in test["support"]]
    t = (i.x[0] / j.x[0]) ** 2
    d, g = (l - t * h for l, h in zip(i.coeff, j.coeff, strict=True))
    check(d > 0 and g + Q("0.3") * d < 0)
    lower = (t * j.y[0] - i.y[1] + (g + Q("0.3") * d) * p.bounds[1][1]) / (i.weight + t * j.weight)
    check(lower == Q(test["value"]) > Q("0.38"))
    small = ngc["input"] | {"data": [r for r in ngc["input"]["data"] if r[0] in test["support"]]}
    check(profile.study(small)["models"]["2"]["train"]["value"] == test["value"])


def main(out, lean):
    rebuild()
    cases = {}
    for name in CASES:
        result = profile.study(tomllib.loads((EXAMPLES / (name + ".toml")).read_text()))
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(result))
        cases[name] = profile.audit(profile.replay(path))
        proof = profile.certificate(cases[name])
        if lean:
            print(
                "LEAN_VERIFIED",
                name,
                verify(proof, theorem=THEOREM, also=profile.LEMMAS),
                flush=True,
            )
        lab.write_file(out / (name + ".lean"), proof)
    controls(cases)
    print("PROFILE_CHECKS_OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.out, args.verify)
