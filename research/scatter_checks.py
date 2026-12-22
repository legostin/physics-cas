"""Replay inverse synthesis, independent forward predictions and exported field laws."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import field, lab, scatter, workflow
from physics_cas.drive_models import check
from physics_cas.field_lean import THEOREM as FIELD
from physics_cas.lean import verify
from physics_cas.scatter_lean import LEMMAS, certificate
from physics_cas.synthesis_lean import THEOREM

from .scatter_inputs import OTHER, ROOT, TRUE, long_profile, physical, rebuild

LEAN = ("opened", "pair", "long", "contrast")
FIELDS = ("direct", "dual")


def validate(reports):
    r = reports["plan"]
    plan = r["plan"]
    check(r["inverse"]["real_complete"] and len(r["models"]) == 8)
    check(plan["selected"] == ["pad4"] and plan["separated"] == 28)
    check(Q(plan["margin"]) > Q(7, 1000))
    for key, winner, truth in (("opened", "m01", TRUE), ("other", "m05", OTHER)):
        out = reports[key]
        check(out["plan"] == plan and out["forecasts"] == r["forecasts"])
        check(out["survivors"] == [winner] and out["validation"][winner] == "compatible")
        check(tuple(map(Q, out["models"][winner]["impedances"])) == truth)
    check(
        not reports["lossless"]["plan"]["selected"] and reports["noisy"]["plan"]["separated"] == 21
    )
    check(reports["wrong"]["inverse"]["status"] == "inconsistent")
    check(reports["two"]["models"] == {"m00": r["models"]["m01"]})
    pair = reports["pair"]
    check(pair["duals"] == {"m00": "m01", "m01": "m00"} and pair["plan"]["selected"] == ["phase"])
    check(reports["long"]["models"]["m00"]["impedances"] == list(map(str, long_profile())))
    stress = reports["contrast"]["stress"]["m00"]
    check(stress["status"] == "overlap_everywhere" and stress["distinct"])
    check(stress["experiment"]["selected"] == ["test2_2"])
    check(Q(stress["experiment"]["margin"]) > Q(33, 100))
    profile = tuple(map(Q, reports["contrast"]["models"]["m00"]["impedances"]))
    reversed_profile = tuple(map(Q, stress["reversed"]))
    check(reversed_profile[8] == 25 * profile[8] and reversed_profile[9] == 25 * profile[9])
    for i in range(41):
        x = Q(i, 20) - 1
        for s in (Q(1), Q(1, 2)):
            R, T, _ = physical(profile, x, s)
            RR, TT, _ = physical(reversed_profile, x, s)
            check(T == TT and abs(R - RR) <= (0 if s == 1 else Q(1, 100)))
    for k, Z in (("profile", profile), ("reversed", reversed_profile)):
        y = physical(Z, Q(0), Q(9, 10))[0]
        check(y == Q(stress["forecasts"][k]["test2_2"]["nominal"]))
    count = 0
    for case in ("plan", "pair", "two", "long", "contrast"):
        item = reports[case]
        p = scatter.read(item["input"])
        for name, m in item["models"].items():
            z = tuple(map(Q, m["impedances"]))
            for x, y in p.training.items():
                R, T, _ = physical(z, x, Q(1))
                check(y == R and R + T == 1)
                count += 1
            if p.sweep:
                s, measure = p.sweep
                for x, (a, b) in measure.items():
                    R, T, _ = physical(z, x, s)
                    check(R / T == a and 1 / T == b)
                    count += 1
            for label, (mode, x, interval, _, _) in p.points.items():
                band = item["forecasts"][name][label]
                for s in sorted({interval.lo, interval.mid, interval.hi}):
                    R, T, phase = physical(z, x, s)
                    RR, TT, _ = physical(z[::-1], x, s)
                    check(TT == T)
                    y = {"left": R, "right": RR, "through": T, "real": phase, "loss": 1 - R - T}[
                        mode
                    ]
                    a, b = map(Q, band["range"])
                    check(a <= y <= b)
                    if s == interval.mid:
                        check(Q(band["nominal"]) == y)
                        if label in item["plan"]["selected"]:
                            q = item["balance"][name][label]
                            check(
                                Q(q["reflected"]) == R
                                and Q(q["transmitted"]) == T
                                and sum(map(Q, q["absorbed"])) == 1 - R - T
                            )
                    count += 1
    rows = reports["long"]["input"]["sweep"]["samples"]
    return {
        "checked_settings": count,
        "minimum_through": str(min(Q(t) / Q(i) for _, i, _, t in rows)),
        "selected": {k: v["pad4"]["outer"] for k, v in r["forecasts"].items()},
    }


def main(out, lean):
    studies, _ = rebuild()
    reports = {}
    for name, spec in studies.items():
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(scatter.study(spec)))
        reports[name] = scatter.replay(path)
    lab.write_file(out / "controls.json", lab.encode(validate(reports)))
    joined = workflow.run(ROOT / "workflow/scatter.toml")
    lab.write_file(out / "scatter.json", lab.encode(joined))
    for name in ("plan", "opened", "other", "two"):
        check(lab.encode(joined["results"][name]) == lab.encode(reports[name]))
    for name in LEAN:
        proof = certificate(reports[name])
        if lean:
            print("LEAN_VERIFIED", name, verify(proof, theorem=THEOREM, also=LEMMAS), flush=True)
        lab.write_file(out / (name + ".lean"), proof)
    for name in FIELDS:
        row = joined["results"][name]
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(row))
        proof = field.replay(path).certificate()
        if lean:
            print("LEAN_VERIFIED", name, verify(proof, theorem=FIELD), flush=True)
        lab.write_file(out / (name + ".lean"), proof)
    print("SCATTER_CHECKS_OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    main(a.out, a.verify)
