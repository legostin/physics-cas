"""Contrasts cancelling a source drift and an independent receiver level."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache

from .hierarchy_fit import compile_rows
from .levels_models import number
from .mixing_bounds import Turn, domain, hardest, limits, scenario
from .mixing_cover import (
    Cut,
    Row,
    balance,
    check,
    cost,
    endpoints,
    polygon,
    split,
    supports,
)
from .relay import readings


def receiver(spec, base):
    """Turn a counterfactual change or observations into one-sided gates on level + z."""
    check(isinstance(spec, dict))
    if spec.keys() == {"first", "last", "maximum"}:

        def end(name, y, s):
            val = spec[name]
            check(isinstance(val, list) and len(val) == 2)
            t, d = map(number, val)
            check(d >= 0)
            return Row(t - base, d, y, s, name)

        return [end("first", Q(0), 1), end("last", number(spec["maximum"]), -1)]
    check({"rows", "response", "gate"} <= spec.keys() <= {"rows", "response", "gate", "sampling"})
    mode = spec.get("sampling", "some")
    check(mode in ("some", "center", "all"))
    c, k = map(number, (spec["response"], spec["gate"]))
    check(c != 0 and k >= 0)
    rows = readings(spec["rows"])
    check(2 <= len(rows) <= 128)
    out = []
    for key, r in rows.items():
        t = (r.l + r.r) / 2 - base
        d = (r.r - r.l) / 2
        g = r.gate(k)
        a, b = sorted((g.low / c, g.high / c))
        if mode == "all" and d:
            for s in (-1, 1):
                out.extend([Row(t + s * d, Q(0), a, 1, key), Row(t + s * d, Q(0), b, -1, key)])
        else:
            width = d if mode == "some" else Q(0)
            out.extend([Row(t, width, a, 1, key), Row(t, width, b, -1, key)])
    return out


def setup(spec):
    check(
        isinstance(spec, dict)
        and {"source", "target", "sampling"}
        <= spec.keys()
        <= {"source", "target", "sampling", "certificate", "witness"}
    )
    check(not ("certificate" in spec and "witness" in spec))
    src = spec["source"]
    check(isinstance(src, dict) and "certificate" not in src)
    table, turn, jump, _, models = scenario(src)
    mode = spec["sampling"]
    check(mode in ("some", "center", "all"))
    if mode != "some":
        mid = [replace(r, width=Q(0)) for r in table]
        turn = Turn.load(mid, src["turn"])
        t, _ = limits(src["law"])
        models = {
            k: domain(turn, t, Q(m["energy"])) | {"norm": m["norm"]} for k, m in models.items()
        }
        if mode == "all":
            mid.extend(
                replace(r, t=r.t + s * r.width, width=Q(0))
                for r in table
                if r.width
                for s in (-1, 1)
            )
        table = mid
    base = Q(0)
    if "observations" in src["data"]:
        data = src["data"]
        base = compile_rows(data["observations"])[data["select"][0][0]][0]
    target = receiver(spec["target"], base)
    model = hardest(models)
    return Problem(tuple(table), tuple(target), jump, model), turn, models


@dataclass(frozen=True)
class Problem:
    source: tuple
    target: tuple
    jump: Q | None
    model: dict

    @property
    def energy(self):
        return Q(self.model["energy"])

    @property
    def speed(self):
        return Q(self.model["total_speed"])

    @property
    def rate(self):
        return Q(self.model["speed"])

    @property
    def box(self):
        return tuple(map(Q, self.model["box"]))

    def make(self, w, raw=None):
        if raw is None:
            raw = self.source
        n = len(raw)
        check(len(w) == n + len(self.target) and all(type(x) is int for x in w))
        a, b = w[:n], w[n:]
        y = cost(raw, a, self.speed, self.jump) if any(a) else Q(0)
        check(not sum(b))
        for r, q in zip(self.target, b, strict=True):
            check(q * r.side >= 0)
            y += q * r.y - abs(q) * r.width * self.rate
        return Cut.from_bound(tuple(r.t for r in (*raw, *self.target)), w, y, self.energy)

    def balanced(self, w, source=None):
        """Only source times carry a drift. The receiver weights already sum to zero."""
        raw = self.source if source is None else source
        support = [i for i in range(len(raw)) if w[i]]
        if not support:
            return self.make(tuple(w), raw)
        i = min(support, key=lambda k: raw[k].t)
        j = max(support, key=lambda k: raw[k].t)
        dummy = [replace(r, t=Q(0)) for r in self.target]
        return self.make(balance([*raw, *dummy], w, i, j), raw)

    def refine(self, cut, count):
        if count == 0:
            return ()
        w = cut.weights
        raw = self.source
        support = [i for i, r in enumerate(raw) if w[i] and r.width]
        ids = sorted(support, key=lambda i: -abs(w[i]) * raw[i].width)[:count]
        if not ids:
            return ()
        ratio = self.box[3] / self.box[0]
        curvature = self.energy * (ratio + 1 / ratio) / 2
        try:
            return tuple(self.balanced(w, rows) for rows in endpoints(raw, ids, curvature))
        except ValueError:
            return ()


@lru_cache(maxsize=128)
def directions(n):
    """Outer tangent intersections, including both ends of the diameter."""
    return ((-1, 0, 1), *polygon(n), (1, 0, 1))


@dataclass(frozen=True)
class Cell:
    problem: Problem
    box: tuple
    arc: tuple

    def divide(self, mark):
        if mark in (-1, -2):
            return tuple(replace(self, box=b) for b in split(self.box, mark))
        if mark == -3:
            l, h = self.arc
            check(l + 1 < h, "Угловой сектор больше не делится")
            m = (l + h) // 2
            # Share the middle ray. Each triangle is entirely in one child.
            return replace(self, arc=(l, m)), replace(self, arc=(m, h))
        p = self.problem
        i = -4 - mark
        check(0 <= i < len(p.source))
        r = p.source[i]
        check(r.width > 0)

        def child(s):
            x = replace(r, t=r.t + s * r.width / 2, width=r.width / 2)
            return replace(self, problem=replace(p, source=(*p.source[:i], x, *p.source[i + 1 :])))

        return child(-1), child(1)

    def covers(self, cut, n):
        l, h = self.arc
        angles = directions(n)[l : h + 1]
        for a, b, u, v, w in cut.vertices(self.box):
            if min(a, b) <= 0 or not supports(a, b, u, v, w, angles):
                return False
        return True


def leaves(problem, n, tree, size):
    check(isinstance(tree, list) and 1 <= len(tree) <= 65535)
    stack = [(Cell(problem, problem.box, (0, n + 1)), 0)]
    used = set()
    for token in tree:
        check(stack and type(token) is int and token < size)
        cell, depth = stack.pop()
        if token < 0:
            check(depth < 64)
            left, right = cell.divide(token)
            stack.extend([(right, depth + 1), (left, depth + 1)])
        else:
            used.add(token)
            yield cell, depth, token
    check(not stack and len(used) == size, "Пропуск в покрытии или лишние веса")


def unpack(proof, size):
    """Sparse rows for publication. Require a unique signed decimal encoding."""
    check(isinstance(proof, dict))
    if "cuts" not in proof:
        return proof
    check(proof.keys() == {"cuts", "tree", "sides", "refine"})
    entries = proof["cuts"]
    check(isinstance(entries, list) and 1 <= len(entries) <= 4096)
    weights = []
    for row in entries:
        check(isinstance(row, str) and 0 < len(row) <= 164 * size)
        v = [0] * size
        last = -1
        for pair in row.split(" "):
            i, _, x = pair.partition(":")
            check(0 < len(i) <= 6 and 0 < len(x) <= 157)
            j, w = int(i), int(x)
            check(pair == f"{j}:{w}" and w and last < j < size)
            v[j] = w
            last = j
        weights.append(v)
    return {"weights": weights, **{k: proof[k] for k in ("tree", "sides", "refine")}}


def verify(problem, proof):
    proof = unpack(proof, len(problem.source) + len(problem.target))
    check(isinstance(proof, dict) and proof.keys() == {"weights", "tree", "sides", "refine"})
    n, depth = proof["sides"], proof["refine"]
    check(type(n) is int and 2 <= n <= 512 and type(depth) is int and 0 <= depth <= 6)
    ws = proof["weights"]
    check(isinstance(ws, list) and 1 <= len(ws) <= 4096)
    for w in ws:
        check(isinstance(w, list) and all(type(v) is int and v.bit_length() <= 512 for v in w))
        check(len(w) == len(problem.source) + len(problem.target))
    bound = [None] * len(ws)

    @lru_cache(maxsize=512)
    def direct_cut(i, source):
        return problem.make(tuple(ws[i]), source)

    @lru_cache(maxsize=128)
    def deep(i, source):
        return replace(problem, source=source).refine(direct_cut(i, source), depth)

    direct = refined = matrices = height = 0
    uses = [0] * len(ws)
    for cell, d, i in leaves(problem, n, proof["tree"], len(ws)):
        uses[i] += 1
        height = max(height, d)
        source = cell.problem.source
        cut = direct_cut(i, source)
        margin = cut.bound / sum(map(abs, cut.weights))
        if bound[i] is None or margin < bound[i]:
            bound[i] = margin
        if cell.covers(cut, n):
            direct += 1
            steps = 1
        else:
            finer = deep(i, source)
            check(finer and all(cell.covers(v, n) for v in finer), "Не покрыта область параметров")
            refined += 1
            steps = len(finer)
        matrices += 4 * (cell.arc[1] - cell.arc[0] + 1) * steps
    aux = [any(w[len(problem.source) :]) for w in ws]
    return {
        "leaves": sum(uses),
        "depth": height,
        "matrices": matrices,
        "uses": uses,
        "refined": refined,
        "direct": direct,
        "angle_splits": proof["tree"].count(-3),
        "time_splits": sum(i <= -4 for i in proof["tree"]),
        "with_target": sum(x for x, flag in zip(uses, aux, strict=True) if flag),
        "minimum_normalized_bound": str(min(bound)),
    }
