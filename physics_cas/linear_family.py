"""Sparse witnesses and sharp linear queries on finite two-sided observations.

Each independent output uses the same design. Keep all projections unconditional
on the chosen support. Certificates use the repair LP format throughout.
"""

from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from . import repair_fit as lp
from .contrast import dot
from .drive_fit import old
from .feedback_graphs import fit, projection
from .feedback_models import unit
from .repair_models import Band as Reading
from .repair_models import check


def kernel(rows):
    return [tuple(map(Q, v)) for v in sp.Matrix(rows).nullspace()]


def readings(rows, rhs, error):
    return tuple(
        Reading(str(i), row, Q(0), y, error)
        for i, (row, y) in enumerate(zip(rows, rhs, strict=True))
    )


class Family:
    """Report and verify the full polyhedron, including invisible directions."""

    def __init__(self, rows, outputs, error, denominator, saved=None):
        self.rows = rows
        self.ids = tuple(range(len(rows[0])))
        self.null = kernel(rows)
        self.saved = saved
        self.constraints = [readings(rows, y, error) for y in outputs]
        self.queries = {}
        fits = [fit(c, self.ids, old(saved, "outputs", i)) for i, c in enumerate(self.constraints)]
        self.feasible = all("conflict" not in f for f in fits)
        self.result = {
            "rank": len(self.ids) - len(self.null),
            "kernel": [list(map(str, v)) for v in self.null],
            "compatible": self.feasible,
            "outputs": [{"fit": f} for f in fits],
            "queries": self.queries,
        }
        if not self.feasible:
            return
        self.ranges = [self.project(unit(len(self.ids), j)) for j in self.ids]
        self.point = []
        for i, record in enumerate(self.result["outputs"]):
            limits = [None if interval is None else interval[i] for interval in self.ranges]
            record["ranges"] = limits
            info = self.sparse(i, limits, denominator)
            record.update(info)
            self.point.append(tuple(map(Q, info["representative"])))

    def project(self, goal):
        """Exact interval per output, or a null vector witnessing unboundedness."""
        check(self.feasible and len(goal) == len(self.ids))
        key = ",".join(map(str, goal))
        if key not in self.queries:
            for v in self.null:
                if dot(v, goal):
                    self.queries[key] = {"ray": list(map(str, v))}
                    break
            else:
                self.queries[key] = {
                    "bounds": [
                        projection(c, self.ids, goal, old(self.saved, "queries", key, "bounds", i))
                        for i, c in enumerate(self.constraints)
                    ]
                }
        item = self.queries[key]
        return None if "ray" in item else [r["range"] for r in item["bounds"]]

    def sparse(self, i, limits, denominator):
        """Enumerate all sparsest supports, skipping only provably required columns."""
        required = [j for j, b in enumerate(limits) if b and not Q(b[0]) <= 0 <= Q(b[1])]
        removable = [j for j in self.ids if j not in required]
        trials = []
        options = []
        c = self.constraints[i]
        for size in range(len(removable) + 1):
            for extra in combinations(removable, size):
                ids = tuple(sorted([*required, *extra]))
                trial = fit(c, ids, old(self.saved, "outputs", i, "trials", len(trials)))
                trials.append({"ids": list(ids), "fit": trial})
                if "conflict" not in trial:
                    options.append(len(trials) - 1)
            if options:
                break
        check(options)
        choices = []
        for index in options:
            t = trials[index]
            x = [Q(0)] * len(self.ids)
            for j, v in zip(t["ids"], t["fit"]["point"], strict=True):
                x[j] = Q(v)
            # Short fractions are a preference, never an identifiability claim.
            short = denominator + 1
            centers = {j: sum(map(Q, limits[j])) / 2 if limits[j] else x[j] for j in t["ids"]}
            for d in range(1, denominator + 1):
                y = x.copy()
                for j, center in centers.items():
                    y[j] = center.limit_denominator(d)
                if all(abs(dot(r.row, y) - r.residual) <= r.width for r in c):
                    short = d
                    x = y
                    break
            lp.validate_point(c, self.ids, x, Q(1))
            choices.append((short, index, x))
        _, index, point = min(choices)
        return {
            "required": required,
            "trials": trials,
            "minimal": options,
            "selected": index,
            "representative": list(map(str, point)),
        }
