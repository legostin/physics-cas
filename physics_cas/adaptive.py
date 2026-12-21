"""Worst-case identification by sequential measurements with real-valued outcomes."""

import re
from fractions import Fraction as Q
from itertools import combinations, pairwise

from .contrast import Limit, dot
from .projection import (
    Work,
    contains,
    eliminate,
    extend,
    intersect,
    normalize,
    project,
    simplify,
    union,
    witness,
)


def bands(cell, probes, observed, future, asked, inside):
    """Compile a cell into (parameters, offsets, readings) halfspaces."""
    n = len(cell["box"])
    m = len(future)
    for i, (low, high) in enumerate(cell["box"]):
        row = tuple(int(j == i) for j in range(n + m))
        yield row, Q(high)
        yield tuple(-c for c in row), -Q(low)
    for k, y in observed.items():
        c, coeffs, e = cell["signals"][k]
        d = Q(y) - Q(c)
        radius = Q(probes[k].error) + (-Q(e) if inside else Q(e))
        row = tuple(map(Q, coeffs)) + (0,) * m
        yield normalize(row, d + radius)
        yield normalize(tuple(-v for v in row), radius - d)
    for i in asked:
        k = future[i]
        c, coeffs, e = cell["signals"][k]
        radius = Q(probes[k].error) + (-Q(e) if inside else Q(e))
        row = tuple(map(Q, coeffs)) + tuple(-int(i == j) for j in range(m))
        yield normalize(row, radius - Q(c))
        yield normalize(tuple(-v for v in row), radius + Q(c))


def choices(report, probes, observed, inside, readings, work):
    """Substitute the actual readouts and recover one fit per possible family."""
    result = {}
    for name in report["survivors"]:
        for idx, cell in enumerate(report["families"][name]["cells"]):
            if not cell["inner_vertices" if inside else "outer_vertices"]:
                continue
            n = len(cell["box"])
            rows = bands(cell, probes, observed | readings, (), (), inside)
            point = witness(simplify(rows), n, work)
            if point is not None:
                result[name] = {"cell": idx, "values": list(map(str, point))}
                break
    return result


def outline(points):
    """Oriented boundary of a planar convex hull, including both sides of a segment."""
    points = sorted(set(points))
    for seq in (points, reversed(points)):
        half = []
        for x, y in seq:
            while len(half) > 1:
                (a, b), (u, v) = half[-2:]
                if (u - a) * (y - b) > (v - b) * (x - a):
                    break
                half.pop()
            half.append((x, y))
        for (a, b), (u, v) in pairwise(half):
            yield v - b, a - u


def planar(corners, asked, work, errors=None):
    """Project the affine centres and add the error box by its support function."""
    if not corners or (errors is None and any(corners[0].radii[i] < 0 for i in asked)):
        return None
    if not asked:
        return ()
    dims = len(corners[0].values)
    directions = [tuple(sign if j == i else 0 for j in asked) for i in asked for sign in (-1, 1)]
    points = [tuple(p.values[i] for i in asked) for p in corners]
    if len(asked) == 2:
        directions.extend(outline(points))
    work.charge(len(points) * len(directions))
    bounds = []
    for v in directions:
        row = [0] * dims
        for i, a in zip(asked, v, strict=True):
            row[i] = a
        support = max(dot(v, x) for x in points)
        pad = sum(abs(row[i]) * corners[0].radii[i] for i in asked)
        if errors is None:
            bounds.append(normalize(row, support + pad))
        else:
            rate = sum(abs(a) * errors[i] for a, i in zip(v, asked, strict=True))
            bounds.append(normalize((*v, -rate), support + pad - rate))
    if errors is not None:
        # All component radii must remain nonnegative at the given noise scale.
        lower = max([Q(0)] + [1 - corners[0].radii[i] / errors[i] for i in asked])
        bounds.append(((0, 0, -1), -lower))
    return simplify(bounds)


class Game:
    def __init__(self, report, probes, observed, inside, work, families):
        self.report, self.probes, self.observed = report, probes, observed
        self.inside, self.work = inside, work
        self.menu = tuple(k for k in probes if k not in observed)
        self.axes = tuple(range(len(self.menu)))
        self.cost = tuple(probes[k].cost for k in self.menu)
        self.corners = {}
        for name, family in families.items():
            for point in family.inner if inside else family.outer:
                self.corners.setdefault((name, point.cell), []).append(point)
        self.terminals = {}
        self.states = {}
        self.actions = {}

    def ambiguity(self, asked):
        if asked in self.terminals:
            return self.terminals[asked]
        regions = []
        for name in self.report["survivors"]:
            pieces = []
            for index, cell in enumerate(self.report["families"][name]["cells"]):
                self.work.charge()
                if not cell["inner_vertices" if self.inside else "outer_vertices"]:
                    continue
                if len(asked) <= 2:
                    pieces.append(planar(self.corners[name, index], asked, self.work))
                    continue
                n = len(cell["box"])
                source = bands(cell, self.probes, self.observed, self.menu, asked, self.inside)
                shape = project(simplify(source), range(n), self.work)
                if shape is not None:
                    pieces.append(tuple((row[n:], b) for row, b in shape))
            regions.append(union(pieces))
        ambiguous = union(
            piece
            for a, b in combinations(regions, 2)
            for piece in intersect(a, b, asked, self.work)
        )
        self.terminals[asked] = ambiguous
        return ambiguous

    def moves(self, asked, remaining):
        return [i for i in self.axes if i not in asked and self.cost[i] <= remaining]

    def losing(self, asked, remaining):
        """Histories at which *every* affordable next probe admits a losing answer."""
        key = asked, remaining
        if key in self.states:
            return self.states[key]
        self.work.charge()
        moves = self.moves(asked, remaining)
        blocked = ((),)
        options = []
        for j in moves:
            nxt = tuple(sorted((*asked, j)))
            child = self.losing(nxt, remaining - self.cost[j])
            self.work.charge(len(child))
            guard = union(eliminate(p, j, self.work) for p in child)
            if not guard:
                options = [(j, guard)]
                blocked = ()
                break
            updated = intersect(blocked, guard, asked, self.work)
            if updated != blocked:
                options.append((j, guard))
            blocked = updated
            if not blocked:
                break
        if not moves:
            blocked = self.ambiguity(asked)
        self.actions[key] = options
        self.states[key] = blocked
        return blocked

    def obstruction(self, limit):
        """An adversarial answer to every next move, coherent along each path."""

        def descend(asked, remaining, point):
            self.work.charge()
            moves = self.moves(asked, remaining)
            if not moves:
                read = {self.menu[i]: point[i] for i in asked}
                models = choices(self.report, self.probes, self.observed, True, read, self.work)
                if len(models) < 2:
                    raise ArithmeticError("Нет двух совместимых моделей в листе")
                return {"fits": dict(list(models.items())[:2])}
            answers = {}
            for j in moves:
                nxt = tuple(sorted((*asked, j)))
                cap = remaining - self.cost[j]
                for poly in self.losing(nxt, cap):
                    if contains(eliminate(poly, j, self.work), point):
                        z = extend(poly, point, j)
                        answers[self.menu[j]] = {"value": str(z[j]), **descend(nxt, cap, z)}
                        break
                else:
                    raise ArithmeticError("Нет общего исхода после выбранной пробы")
            return {"answers": answers}

        return {"budget": limit, **descend((), limit, (Q(0),) * len(self.menu))}

    def strategy(self, limit):
        """Export the reachable policy DAG. At each node use the first unblocked probe."""
        memo = {}
        nodes = []

        def descend(asked, remaining):
            if asked in memo:
                return memo[asked]
            idx = len(nodes)
            memo[asked] = idx
            self.work.charge()
            steps = []
            nodes.append({"history": [self.menu[i] for i in asked], "options": steps})
            moves = self.actions[asked, remaining]
            if len(moves) > 2 and not self.states[asked, remaining]:
                # Suppress probes whose removal leaves a complete policy.
                for action in moves[:]:
                    rest = [v for v in moves if v != action]
                    blocked = ((),)
                    for _, guard in rest:
                        blocked = intersect(blocked, guard, asked, self.work)
                        if not blocked:
                            moves = rest
                            break
            for j, guard in moves:
                nxt = tuple(sorted((*asked, j)))
                steps.append(
                    {
                        "probe": self.menu[j],
                        "blocked": [
                            [[[row[i] for i in asked], str(b)] for row, b in poly] for poly in guard
                        ],
                        "next": descend(nxt, remaining - self.cost[j]),
                    }
                )
            return idx

        descend((), limit)
        return nodes


def from_switch(first, decision):
    """Translate a precision-optimal two-probe switch into the same policy format."""
    actions = []
    nodes = [
        {"history": [], "options": [{"probe": first, "blocked": [], "next": 1}]},
        {"history": [first], "options": actions},
    ]
    for rule in decision:
        blocked = [[[[-1], str(-Q(rule["below"]))]]] if "below" in rule else []
        actions.append({"probe": rule["probe"], "blocked": blocked, "next": len(nodes)})
        nodes.append({"history": sorted([first, rule["probe"]]), "options": []})
    return nodes


def solve(r, probes, observed, limit, families):
    upper = r["plan"]["cost"]
    work = Work(limit)
    result = {"cost": upper, "cost_floor": 0, "policy": None, "obstruction": None}
    outer = Game(r, probes, observed, False, work, families)
    inner = Game(r, probes, observed, True, work, families)
    exact = all(
        all(
            cell["inner_vertices"] == cell["outer_vertices"]
            and all(signal[2] == "0" for signal in cell["signals"].values())
            for cell in r["families"][name]["cells"]
        )
        for name in r["survivors"]
    )
    if exact:
        inner = outer
    totals = {0}
    for price in outer.cost:
        totals.update([x + price for x in totals if x + price <= upper])
    previous = 0
    try:
        # Between adjacent subset sums no affordable history changes.
        for price in sorted(totals - {0}):
            cap = price - 1
            if not outer.losing((), cap):
                policy = outer.strategy(cap)
                result.update(cost=previous, policy=policy)
                break
            if inner.losing((), cap):
                tree = inner.obstruction(cap)
                result.update(cost_floor=price, obstruction=tree)
            previous = price
    except Limit as exc:
        result["reason"] = str(exc)
    strategies = r.get("two_step", {}).get("lower", {}).get("adaptive")
    if strategies and len(set(outer.cost)) == 1 and result["cost"] >= 2 * outer.cost[0]:
        first = max(strategies, key=lambda k: Q(strategies[k]["scale"]))
        best = strategies[first]
        if Q(best["scale"]) > 1:
            result.update(
                cost=2 * outer.cost[0],
                policy=from_switch(first, best["switch"]),
                separates_below=best["scale"],
            )
    if result["cost_floor"] > result["cost"]:
        raise ArithmeticError("Несовместимые границы стоимости стратегии")
    result["optimal_cost"] = result["cost"] == result["cost_floor"]
    result["steps"] = work.steps
    return result


def forbidden(option, history, values):
    z = tuple(Q(values[k]) for k in history)
    return any(all(dot(row, z) <= Q(b) for row, b in p) for p in option["blocked"])


def follow(run, items):
    r = run.report
    if not r.get("adaptive"):
        raise ValueError("Нужен отчёт о последовательном плане")
    from .measure import with_readings
    from .measure_models import number

    def numeric(v):
        # Allow exact thresholds copied from JSON, including long fractions.
        if re.fullmatch(r"[+-]?[0-9]{1,1500}(?:[./][0-9]{1,1500})?", v):
            return Q(v)
        return Q(number(v))

    values = with_readings(r["input"], items)["observed"]
    values = {k: numeric(v) for k, v in values.items() if k not in run.observed}
    policy = r["adaptive"]["policy"]
    node = 0
    read = {}
    spent = 0
    work = Work(5000000)
    while True:
        possible = choices(r, run.probes, run.observed, False, read, work)
        if len(possible) < 2:
            if values:
                raise ValueError("Стратегия уже завершена")
            nxt = None
            break
        if policy is None:
            nxt = next((k for k in r["plan"]["probes"] if k not in read), None)
        else:
            info = policy[node]
            action = next(
                (o for o in info["options"] if not forbidden(o, info["history"], read)), None
            )
            nxt = action["probe"] if action else None
            if action:
                node = action["next"]
        if not nxt:
            raise ArithmeticError("Пропущена неоднозначная ветвь")
        if not values:
            break
        if nxt != next(iter(values)):
            raise ValueError("По плану следующая проба " + nxt)
        read[nxt] = values.pop(nxt)
        spent += run.probes[nxt].cost
    confirmed = choices(r, run.probes, run.observed, True, read, work)
    status = (
        "NEXT" if nxt else "IDENTIFIED" if confirmed else "UNRESOLVED" if possible else "REJECTED"
    )
    if spent > r["adaptive"]["cost"] or not confirmed.keys() <= possible.keys():
        raise ArithmeticError("Нарушены условия стратегии")
    return {
        "spent": spent,
        "next": nxt,
        "survivors": list(possible),
        "confirmed_compatible": list(confirmed),
        "status": status,
    }
