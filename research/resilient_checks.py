"""Independent checks for study 057, including exhaustive design on eight pulses."""

import argparse
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from physics_cas import lab, resilient, resilient_lean, workflow
from physics_cas.contrast import dot
from physics_cas.lean import verify
from physics_cas.resilient_models import check, read
from physics_cas.synthesis_lean import THEOREM

from .resilient_inputs import ROOT, curve, rebuild

LEAN = ("pulses", "shape", "opened", "robust")


def pulses(results):
    plan = results["pulses"]["plan"]
    p = read(results["pulses"]["input"])
    # Independently eliminate the unknown common normalization from every pair.
    expected = []
    for option in p.menu:
        r = option.band
        h = Q(p.pulses[r.name]["magnetic"][0])
        c = Q(262144, 969969) * h * h / 64
        check(r.row == (c, c * h**4))
        expected.append((h**4, 2 * r.width / c))
    pair_bounds = {
        (i, j): (x[1] + y[1]) / abs(x[0] - y[0])
        for (i, x), (j, y) in combinations(enumerate(expected), 2)
    }
    ids = range(len(p.menu))

    def width(subset, b):
        if len(subset) < 2 + 2 * b:
            return None
        return max(
            min(pair_bounds[key] for key in combinations(good, 2))
            for good in combinations(subset, len(subset) - 2 * b)
        )

    trials = {}
    for size in range(len(ids) + 1):
        for subset in combinations(ids, size):
            trials[subset] = tuple(width(subset, b) for b in (0, 1))
    winners = []
    for b in (0, 1):
        cost, d, selected = min(
            (sum(p.menu[j].cost for j in s), v[b], s)
            for s, v in trials.items()
            if v[b] is not None and v[b] <= p.tolerance
        )
        winners.append(
            {"cost": cost, "diameter": str(d), "selected": [p.menu[i].band.name for i in selected]}
        )
    check(all(plan[k] == v for k, v in winners[1].items()))
    # A general normalization a changes the condition k>1 to w>a².
    r = results["robust"]
    other = resilient.study(r["input"] | {"target": ["1", "0"]})
    l, h = map(Q, other["ranges"][0])
    check(0 < l <= 1 <= h and Q(r["ranges"][0][0]) > h**2)
    return {
        "plans": len(trials),
        "optima": winners,
        "normalization": other["ranges"],
        "correction": r["ranges"],
        "margin": str(Q(r["ranges"][0][0]) - h**2),
    }


def cheaper(r):
    """Realize each rejected design's common readings, using separate faults on both sides."""
    p = read(r["input"])
    count = 0
    for size in range(r["plan"]["cost"]):
        for subset in combinations(range(len(p.menu)), size):
            for cut in r["plan"]["cuts"]:
                pair = cut["pair"]
                masks = list(map(set, pair["ignored"]))
                x = []
                for ids, values in zip(pair["supports"], pair["points"], strict=True):
                    x.append(dict(zip(ids, map(Q, values), strict=True)))

                def value(i, side, points=x):
                    return sum(v * p.menu[i].band.row[j] for j, v in points[side].items())

                bad = [
                    i
                    for i in subset
                    if abs(value(i, 0) - value(i, 1)) > 2 * p.menu[i].band.width
                    and all(p.menu[i].group not in m for m in masks)
                ]
                if len(bad) > sum(p.faults - len(m) for m in masks):
                    continue
                for i in bad:
                    next(m for m in masks if len(m) < p.faults).add(p.menu[i].group)
                for side, m in enumerate(masks):
                    for item in p.data:
                        b = item.band
                        actual = sum(v * b.row[j] for j, v in x[side].items())
                        check(item.group in m or abs(actual - b.residual) <= b.width)
                for i in subset:
                    active = [value(i, k) for k, m in enumerate(masks) if p.menu[i].group not in m]
                    if active:
                        mid = sum(active) / len(active)
                        check(all(abs(v - mid) <= p.menu[i].band.width for v in active))
                count += 1
                break
            else:
                raise ValueError("Нет свидетеля для более дешёвого набора")
    return count


def vertices(r):
    """Intersect pairs of boundary lines in the original two-parameter models."""
    p = read(r["input"])
    out = {}
    for ids in combinations(range(5), 2):
        feasible = {}
        for exclude in [None, *range(6)]:
            rows = [s.band for j, s in enumerate(p.data) if j != exclude]
            lines = [
                (b.row[ids[0]], b.row[ids[1]], b.residual + side * b.width)
                for b in rows
                for side in (-1, 1)
            ]
            points = set()
            for (a, b, c), (d, e, f) in combinations(lines, 2):
                det = a * e - b * d
                if det:
                    x, y = (c * e - b * f) / det, (a * f - c * d) / det
                    if all(
                        abs(x * u.row[ids[0]] + y * u.row[ids[1]] - u.residual) <= u.width
                        for u in rows
                    ):
                        points.add((x, y))
            if points:
                check(all(x > 0 and y > 0 for x, y in points))
                feasible["all" if exclude is None else p.data[exclude].group] = points
        if not feasible:
            continue
        vs = set.union(*feasible.values())
        scores = [dot((ids[0] - 2, ids[1] - 2), (x, y)) for x, y in vs]
        q = [(x * (ids[0] - 2) + y * (ids[1] - 2)) / (2 * (x + y)) for x, y in vs]
        item = next(v for v in r["trials"] if v["ids"] == list(ids))
        check(item["ranges"] == [[str(min(scores)), str(max(scores))]])
        out[str(ids)] = {
            "omissions": sorted(feasible),
            "vertices": len(vs),
            "q0": [str(min(q)), str(max(q))],
        }
    check(len(out) == len(r["supports"]) == 4)
    return out


def controls(runs):
    d = runs["desi"]
    check(cheaper(d) == 176)
    check(Q("1.20073") < Q(d["precision"]["scale"]) < Q("1.20074"))
    survey = {}
    for factor in ("1", "1.1", "1.25", "1.5", "2"):
        result = resilient.study(curve(Q(factor)))
        survey[factor] = {
            k: result[k] for k in ("status", "relative", "a", "b", "ignored") if k in result
        }
    return {"pulses": pulses(runs), "powers": vertices(d), "cheaper": 176, "sensitivity": survey}


def generate(folder, lean):
    rebuild()
    flow = workflow.run(ROOT / "examples/workflow/resilient.toml")
    runs = flow["results"]
    lab.write_file(folder / "resilient.json", lab.encode(flow))
    for key, item in runs.items():
        if item["format"] == resilient.FORMAT:
            resilient.audit(item)
        lab.write_file(folder / (key + ".json"), lab.encode(item))
    lab.write_file(folder / "controls.json", lab.encode(controls(runs)))
    for k in LEAN:
        src = resilient_lean.certificate(runs[k])
        lab.write_file(folder / (k + ".lean"), src)
        if lean:
            print(k, verify(src, theorem=THEOREM, also=resilient_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
