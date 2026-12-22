"""Study 038. Independent transfer identities, held-out controls and certificate replay."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import drive, lab
from physics_cas.drive_models import action, check, read
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .drive_inputs import EXAMPLES, axial_actions, excite, old_actions, rebuild, source

LEAN = ("training", "noisy", "plan", "opened", "axial")


def identities(spec, first):
    # Compare rational functions by direct inversion, independently of moment tests.
    z = sp.Symbol("z")

    def transfer(m):
        poly = (1 + m.lag * z**2) * m.mass - z * m.stiffness
        return m.ports * poly.inv() * m.ports.T

    direct, mixed, twin, relay = read(spec).models
    check((transfer(direct) - transfer(mixed)).applyfunc(sp.cancel).is_zero_matrix)
    check(relay.stiffness == old_actions()[1].stiffness)
    pulses = {}
    scaled = []
    for m in (twin, relay):
        pulse = source(m)
        check(min(pulse) == 0 and pulse[0] == 1)
        check(excite(m, first, pulse) == first["data"])
        pulses[m.name] = list(map(str, pulse[:4]))
        scaled.append(transfer(m) * sum(v * z**i for i, v in enumerate(pulse)))
    check((scaled[0] - scaled[1]).applyfunc(sp.cancel).is_zero_matrix)
    check(not (transfer(twin) - transfer(relay)).applyfunc(sp.cancel).is_zero_matrix)
    return pulses


def validate(results):
    first = results["training"]
    blind = first["inverse"]["shared"]
    check(blind["degree"] == 4 and blind["synthesis"]["other_real_roots"] == 0)
    check([x["hidden"] for x in blind["synthesis"]["roots"]] == ["-7/8", "-3/4", "3/8", "1/2"])
    check(
        [x["positive_rank_one"] for x in blind["synthesis"]["roots"]] == [False, True, True, False]
    )
    plan = results["plan"]
    check([x["model"] for x in blind["actions"]] == plan["input"]["models"][2:])
    check(all(x["fit"]["error"] == "0" for x in blind["actions"]))
    check(plan["equivalence"]["representatives"] == ["direct", "hidden1", "hidden2"])
    pulses = identities(plan["input"], first["input"])
    noisy = results["noisy"]
    check(noisy["visible"]["excluded"] and Q(noisy["visible"]["lower"]) > Q(7, 1000))
    check(noisy["inverse"]["shared"]["status"] == "uncalibrated")
    check(all(v["error"] == "1/2500" and v["compatible"] for v in noisy["fits"].values()))
    design = plan["plan"]
    check(len(design["trials"]) == 39 and design["threshold"] == "387/2000")
    check(design["guaranteed"] and design["selected"] == ["fall", "ref1"])
    for t in design["trials"]:
        if "ref1" not in t["devices"]:
            check(any(v["threshold"] == "0" for v in t["pairs"]))
    opened = results["opened"]
    check(drive.observe(plan, opened["input"]["data"]) == opened)
    check({k for k, v in opened["fits"].items() if v["compatible"]} == {"hidden2"})
    minus = drive.study(
        plan["input"] | {"budget": 0, "data": {"fall": opened["input"]["data"]["fall"]}}
    )
    check([k for k, v in minus["fits"].items() if v["error"] == "0"] == ["hidden1", "hidden2"])
    direct, indirect = axial_actions()
    for key, m, count in (
        ("two", old_actions()[0], 1),
        ("ordinary", direct, 1),
        ("axial", indirect, 2),
    ):
        case = results[key]
        actions = case["inverse"]["shared"]["actions"]
        check(len(actions) == count and all(a["fit"]["error"] == "0" for a in actions))
        # Changing the sign of the hidden coordinate preserves all ports.
        bases = [sp.eye(m.mass.rows)]
        if count == 2:
            bases.append(sp.diag(1, 1, -1))
        recovered = [action(a["model"], 2) for a in actions]
        check(
            sum(
                candidate.stiffness == b.T * m.stiffness * b
                and candidate.mass == b.T * m.mass * b
                and candidate.ports == m.ports * b
                and candidate.lag == m.lag
                for candidate in recovered
                for b in bases
            )
            == 1
        )
        check(case["visible"]["excluded"] == (count == 2))
    return {
        "equal_transfer": ["direct", "mixed"],
        "equal_outputs_for_all_times": pulses,
        "without_reference": minus["fits"],
    }


def main(out, lean):
    results = {}
    for name in rebuild():
        spec = tomllib.loads((EXAMPLES / (name + ".toml")).read_text())
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(drive.study(spec)))
        results[name] = drive.audit(drive.replay(path))
        if name in LEAN:
            proof = drive.certificate(results[name])
            if lean:
                print(
                    "LEAN_VERIFIED",
                    name,
                    verify(proof, theorem=THEOREM, also=drive.LEMMAS),
                    flush=True,
                )
            lab.write_file(out / (name + ".lean"), proof)
    lab.write_file(out / "controls.json", lab.encode(validate(results)))
    print("DRIVE_CHECKS_OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.out, args.verify)
