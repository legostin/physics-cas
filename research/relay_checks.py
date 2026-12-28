"""Reproduce the locked transfer, then the sign and deletion diagnostics in 080."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, relay, relay_lean, workflow
from physics_cas.lean import verify
from physics_cas.relay_fit import check
from physics_cas.synthesis_lean import THEOREM

from .relay_controls import comparison, diagnose, flipped
from .relay_inputs import COMMIT, FLOW, HASH, PACKET, PROTOCOL, WIDTHS, inputs, load

KEYS = ["links", "good", "bad", "frozen", *WIDTHS]
PROOFS = KEYS[1:]


def validate(results):
    for key, s in inputs().items():
        check(load(key) == s)
    check(results["good"]["joint"] == {"source": {"first": "possible", "other": "refuted"}})
    check(results["bad"]["status"] == "refuted")
    check(results["frozen"]["input"] == load("frozen"))
    locked = {}
    for key in WIDTHS:
        r = results[key]
        spec = r["input"]
        check(spec == load("frozen") | load(key))
        check(r["null"] == r["status"] == "possible")
        check(all(v == "possible" for d in r["joint"].values() for v in d.values()))
        locked[key] = {}
        for label, c in r["channels"].items():
            locked[key][label] = comparison(spec, c, label)
            for name in c["models"]:
                for p in c["profiles"]:
                    case = relay.fixed(c, name, p)
                    check(
                        [g["status"] for g in case["some"]["gates"].values()]
                        == ["refuted", "possible", "possible"]
                    )
                    ok = label == "E3_Cs" or key in ("standard", "dates")
                    check(
                        case["every"]["gates"]["2"]["status"] == ("possible" if ok else "refuted")
                    )
            check(
                all(
                    x["status"] == "possible"
                    for k, x in c["null"]["some"]["gates"].items()
                    if k != "1"
                )
            )
        check(r["channels"]["E3_E2"]["null"]["some"]["required"] == ["580880/416833"] * 2)

    post = {}
    for key in WIDTHS:
        r = results[key]
        signs = flipped(r["input"], r["channels"]["E3_E2"])
        if key == "standard":
            for name, n in (("a", 1), ("b", 11)):
                check(len(signs[name]["every"]["strict_improvement_after_dropping"]) == n)
            check(Q(signs["b"]["every"]["required"][1]) < Q("1.104"))
        post[key] = {"deletions": diagnose(r, key == "standard"), "reversed": signs}
    return {
        "archive": HASH,
        "frozen_commit": COMMIT,
        "forecast": PACKET,
        "protocol": PROTOCOL,
        "locked_checks": locked,
        "after_opening": post,
    }


def run(folder, lean=False):
    from .relay_figure import figure

    flow = workflow.run(FLOW)
    r = flow["results"]
    checks = validate(r)
    lab.write_file(folder / "relay.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(checks))
    lab.write_file(folder / "ranges.svg", figure(r))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(r[k]))
    for k in PROOFS:
        proof = relay_lean.certificate(r[k])
        lab.write_file(folder / f"{k}.lean", proof)
        if lean:
            print(k, verify(proof, theorem=THEOREM, also=relay_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    run(args.folder, args.verify)
