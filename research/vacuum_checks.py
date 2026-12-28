"""Run the minimum frontier, the budget extension and controls of study 083."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, vacuum_lean, workflow
from physics_cas.lean import verify
from physics_cas.shield_modes import check
from physics_cas.synthesis_lean import THEOREM

from .vacuum_audit import validate_all
from .vacuum_inputs import FLOW, NAMES, SCAN, inputs, load, recipe

KEYS = ["toy", "wrong", *NAMES, *SCAN, "aligned", "skew", "reverse", "wide", "small"]
PROOFS = list(KEYS)


def survivors(rows):
    return [z for z in rows if z["status"] == "unresolved"]


def limits(rows):
    keep = survivors(rows)
    check(len(keep) == 2 and all(z["positive_fourier"] for z in keep))
    cells = [c for z in keep for c in z["cells"]]
    check(
        all(
            c["test"] == "passes"
            and c["leading"] == "singular"
            and c["det_order"] == 1
            and c["sign"] == -1
            for c in cells
        )
    )
    return {
        "schemes": [z["scheme"] for z in keep],
        "frequency_ratio_sq_min": str(min(Q(c["frequency_ratio_sq_min"]) for c in cells)),
        "diagonal_response_max": str(max(Q(c["diagonal_response_max"]) for c in cells)),
        "diagonal_times_ratio_sq_max": str(max(Q(c["diagonal_times_ratio_sq_max"]) for c in cells)),
    }


def validate(results):
    a, b, c, d = inputs()
    check(KEYS == list(b | c | d) and FLOW.read_text() == recipe())
    check(all(load(k) == v for k, v in (a | b | c | d).items()))
    table = {k: results[k] for k in KEYS}
    stats = validate_all(table)
    groups = results["full"]["groups"]
    frontier = []
    for d in range(1, 11):
        g = [r for r in groups if r["start"] == d + 1]
        n = ((d + 1) ** 2 + 1) // 2
        check(g and all(z["copies"] == n for z in g))
        frontier.append(
            {
                "degree": d,
                "copies": n,
                "count": len(g),
                "tests": dict(Counter(z["test"] for z in g)),
            }
        )
    check(len(groups) == 35 and len({tuple(r["scheme"]) for r in groups}) == 35)
    check(
        [results[k]["groups"][0]["all_scales"] for k in ("aligned", "skew", "reverse")]
        == ["clock", "saddle", "saddle"]
    )
    for key, tag in NAMES.items():
        r = table[key]
        check(r["input"]["source"]["profile"] == tag)
        check(r["coupling"] == (["-7", "-5"] if tag[-1] == "P" else ["5", "7"]))
        check([z["scheme"] for z in groups] == [z["scheme"] for z in r["groups"]])
        check(all(all(h["leading"] == z["test"] for h in z["cells"]) for z in r["groups"]))
        check(r["counts"] == {"saddle": 27, "clock": 8})
    checks = {}
    for key in (*SCAN, "wide", "small"):
        r = table[key]
        check(r["tried"] == 87 and r["counts"] == {"saddle": 4, "clock": 3, "passes": 2})
        z = limits(r["groups"])
        first = Q(r["coupling"][0]) < 0
        check(z["schemes"] == ([[10, 1, 4], [10, 1, 6]] if first else [[5, 2, 2], [5, 2, 3]]))
        f = {"wide": 36, "small": 1602}.get(key, 64)
        m = {"wide": Q("0.000263"), "small": Q(".000000115")}.get(key, Q("0.000072"))
        check(Q(z["frequency_ratio_sq_min"]) > f * f and Q(z["diagonal_response_max"]) < m)
        check(Q(z["diagonal_times_ratio_sq_max"]) < Q(".761"))
        checks[key] = z
    check([table[k]["groups"][0]["test"] for k in ("toy", "wrong")] == ["stable", "saddle"])
    return {
        "audit": stats,
        "frontier": frontier,
        "profiles": {
            k: {"field": NAMES[k], "coupling": table[k]["coupling"], "counts": table[k]["counts"]}
            for k in NAMES
        },
        "limits": checks,
        "decisions": {
            k: [{"scheme": z["scheme"], "test": z["test"]} for z in table[k]["groups"]]
            for k in ("scan", "flip")
        },
    }


def run(folder, lean=False):
    from .vacuum_figure import figure

    flow = workflow.run(FLOW)
    results = flow["results"]
    z = validate(results)
    lab.write_file(folder / "vacuum.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(z))
    lab.write_file(folder / "stability.svg", figure(z))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
    for k in PROOFS:
        p = vacuum_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=vacuum_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
