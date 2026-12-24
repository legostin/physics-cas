"""Independent exact reconstruction and vertex controls for study 064."""

import argparse
import tomllib
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from physics_cas import calibrate, calibrate_lean, lab, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .calibrate_inputs import PAPERS, inputs, materials, physics
from .coherence_inputs import ROOT

LEAN = ("refuted", "uncertain", "mock", "focused", "known", "anchor")
NAMES = (
    "toy",
    "readout",
    "refuted",
    "unit",
    "known",
    "uncertain",
    "opened",
    "mock",
    "prior",
    "focused",
    "anchor",
)


def require(ok):
    if not ok:
        raise ArithmeticError("Не совпали проверки опыта 064")


def system(r, plan):
    t = r["input"]["table"]
    obs = t["observations"]
    keys = [*obs, *plan["add"]]
    a = sp.Matrix([list(map(Q, r["rows"][k])) for k in keys])
    widths = []
    for k in keys:
        if k in obs:
            lo, hi = map(Q, obs[k]["band"])
            widths.append((hi - lo) / 2)
        else:
            widths.append(Q(t["probes"][k]["error"]))
    return a, widths


def reconstruct(a, widths):
    # Each vertex of the dual weighted l1 problem has independent support.
    # With unbounded q, the old two rows leave a common offset in q free.
    target = sp.Matrix([0, -1] + [0] * (a.cols - 2))
    best = None
    for size in range(1, min(a.shape) + 1):
        for indices in combinations(range(a.rows), size):
            b = a[list(indices), :].T
            if b.rank() != size:
                continue
            cols = list(b.T.rref()[1])
            w = b[cols, :].inv() * target[cols, :]
            if b * w == target:
                err = sum(abs(Q(x)) * widths[i] for i, x in zip(indices, w, strict=True))
                best = err if best is None else min(best, err)
    return best


def vertices(a, widths, cap):
    # Eliminate z via the discovered compensation. For half-difference v,
    # |mean q| <= cap - |v_q|. The maximum contribution of the two products
    # is max(|mean q|, |v_q|)/55. The other mean coordinates fit both old
    # centers. Each half (v_q >= 0 or <= 0) has a convex objective.
    a = a[:, :4].col_join(sp.Matrix([[1, 0, 0, 0]]))
    b = [*widths, Q(cap)]
    if a.rank() < 4:
        require(a.col_join(sp.Matrix([[0, 1, 0, 0]])).rank() > a.rank())
        return None
    best = Q(0)
    for idx in combinations(range(a.rows), 4):
        square = a[list(idx), :]
        if not square.det():
            continue
        inv = square.inv()
        for vals in product(
            *[(-b[i], b[i], Q(0)) if i == len(widths) else (-b[i], b[i]) for i in idx]
        ):
            v = inv * sp.Matrix(vals)
            if all(abs(x) <= y for x, y in zip(a * v, b, strict=True)):
                q = abs(Q(v[0]))
                best = max(best, abs(Q(v[1])) + max(q, cap - q) / 55)
    return best


def check_plans(r, cap=None):
    eligible = []
    for plan in r["design"]["plans"]:
        a, widths = system(r, plan)
        require(a[:2, 1:4].rank() == 2)
        value = reconstruct(a, widths) if cap is None else vertices(a, widths, cap)
        require(plan["worst"] == (str(value) if value is not None else None))
        if value is not None:
            eligible.append((value, plan["add"]))
    if eligible:
        require(min(eligible)[1] == r["design"]["selected"]["add"])
    return [{"add": names, "radius": str(radius)} for radius, names in sorted(eligible)]


def twins(r):
    """Two actual parameter sets including calibration, with identical readings."""
    data = {}
    for s in (1, -1):
        v = sp.Matrix([11, Q(s, 5), -Q(54 * s, 275), Q(7 * s, 425), 11 * s])
        data[str(s)] = {
            "parameters": list(map(str, v[:4])),
            "calibration": str(s),
            "values": {k: str(v.dot(sp.Matrix(list(map(Q, row))))) for k, row in r["rows"].items()},
        }
    a, b = data["1"]["values"], data["-1"]["values"]
    require(a["optical"] == "-1/5" and b["optical"] == "1/5")
    require(all(a[k] == b[k] for k in a if k != "optical"))
    for k, item in r["input"]["table"]["observations"].items():
        lo, hi = map(Q, item["band"])
        require(lo <= Q(a[k]) <= hi)
    return data


def controls(results):
    u = results["uncertain"]
    data = materials()
    for item in data.values():
        require(11 * item["delta"] + 68 * item["electron"] == Q(".0187") * item["F"])
        require(
            item["alpha"]
            + Q(7, 85) * item["delta"]
            - Q(54, 55) * item["electron"]
            + Q(11, 2) * item["term"]
            == 0
        )
    require(results["focused"]["design"]["selected"] == results["prior"]["design"]["selected"])
    require(
        results["known"]["design"]["selected"]["worst"]
        == u["alternative"]["recover"]["optical"]["radius"]
    )
    require(u["forecasts"]["optical"]["ranges"] == [[None, None]])
    require(u["design"] == results["opened"]["design"])
    require(len(u["design"]["plans"]) == 46)
    require("blind" in u["uniform"]["all"]["bound"]["optical"])
    require(results["mock"]["forecasts"]["optical"]["ranges"][0].count(None) == 0)
    finite = {k: check_plans(results[k]) for k in ("unit", "known", "uncertain", "anchor")}
    finite["prior"] = check_plans(results["prior"], 10000)
    require(
        [len(finite[k]) for k in ("unit", "known", "uncertain", "anchor", "prior")]
        == [42, 15, 0, 3, 42]
    )
    variants = {}
    for cap in (0, 1000, 10000, 100000, 1000000):
        r = (
            results["prior"]
            if cap == 10000
            else calibrate.study(u["input"] | {"bounds": {"q": [str(-cap), str(cap)]}})
        )
        plan = r["design"]["selected"]
        require(str(vertices(*system(r, plan), cap)) == plan["worst"])
        variants[str(cap)] = plan
    for width in ("0.000001", "0.3"):
        t, m = physics(width=width)
        alt = calibrate.study({"table": t, **m})
        require(not alt["design"]["selected"]["finite"])
        require(
            Q(alt["alternative"]["recover"]["optical"]["products"]["nuclear"]) == 2 * Q(width) / 11
        )
    return {
        "source_sha256": PAPERS,
        "charges": {k: {j: str(x) for j, x in v.items()} for k, v in data.items()},
        "finite": finite,
        "caps": variants,
        "twins": twins(u),
    }


def generate(folder, lean):
    for k, v in inputs().items():
        require(tomllib.loads((ROOT / f"examples/calibrate/{k}.toml").read_text()) == v)
    flow = workflow.run(ROOT / "examples/workflow/calibrate.toml")
    lab.write_file(folder / "calibrate.json", lab.encode(flow))
    results = flow["results"]
    for k in NAMES:
        lab.write_file(folder / (k + ".json"), lab.encode(results[k]))
    lab.write_file(folder / "controls.json", lab.encode(controls(results)))
    for name in LEAN:
        src = calibrate_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=calibrate_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
