"""Choose whole experiments before reading any of their responses."""

from fractions import Fraction as Q

from .drive_fit import old
from .feedback_models import unit
from .linear_family import kernel
from .passive_rank import radius


def plan(p, saved=None):
    blocks = {name: p.design(run) for name, run in p.runs.items()}
    seed = [v for name in sorted(p.data) for v in blocks[name]]
    trials = []
    scores = []
    for cost, count, keys in [(0, 0, ()), *p.plans()]:
        rows = seed + [v for name in keys for v in blocks[name]]
        null = kernel(rows)
        item = {"cost": cost, "runs": list(keys), "rank": p.width - len(null)}
        widths = []
        if null:
            item["alias"] = list(map(str, null[0]))
        else:
            proofs = [
                radius(
                    rows,
                    tuple(map(int, unit(p.width, j))),
                    old(saved, "trials", len(trials), "proofs", j),
                )
                for j in range(p.width)
            ]
            widths = sorted((Q(a["radius"]) for a in proofs), reverse=True)
            item.update(proofs=proofs, worst_diameter=str(2 * p.error * widths[0]))
        trials.append(item)
        scores.append((len(null), widths, cost, count, keys))
    i = min(range(len(scores)), key=scores.__getitem__)
    return {"trials": trials, "choice": i, "selected": trials[i]["runs"]}
