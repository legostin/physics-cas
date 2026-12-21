"""Critical common error scale for any two measurements, fixed or sequential."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import combinations, product

from .adaptive import Game, choices, planar
from .contrast import Limit
from .projection import Work, eliminate, simplify, witness


@dataclass(frozen=True)
class Section:
    """For scale s, a collision requires lo(s) <= first reading <= hi(s)."""

    lo: tuple
    hi: tuple
    start: Q
    poly: tuple

    def span(self, s):
        return max(a - b * s for a, b in self.lo), min(a + b * s for a, b in self.hi)


def cross(left, right, work):
    work.charge(len(left) * len(right))
    return max((a - c) / (b + d) for a, b in left for c, d in right)


def section(poly, work):
    lo, hi = [], []
    start = Q(0)
    for (x, _, s), b in eliminate(poly, 1, work):
        if s >= 0:
            raise ArithmeticError("Множитель погрешности должен ослаблять каждую границу")
        if x:
            (hi if x > 0 else lo).append((b / x, Q(-s, abs(x))))
        else:
            start = max(start, b / s)
    start = max(start, cross(lo, hi, work))

    # For s >= start, a bound with greater slack already at start and
    # increasing slack faster than another bound can never be active.
    def pareto(rows, sign):
        best = None
        result = []
        for a, b in sorted(rows, key=lambda r: (r[1], sign * r[0])):
            val = sign * a + b * start
            if best is None or val < best:
                result.append((a, b))
                best = val
        return tuple(result)

    return Section(pareto(lo, -1), pareto(hi, 1), start, poly)


def contact(a, b, work):
    return max(a.start, b.start, cross(a.lo, b.hi, work), cross(b.lo, a.hi, work))


def common(groups, s):
    """Closed intervals at a given scale, with a distinct union per continuation."""
    intervals = [[p.span(s) for p in group if p.start <= s] for group in groups.values()]
    if not all(intervals):
        return None
    for x in sorted({lo for group in intervals for lo, _ in group}):
        if all(any(a <= x <= b for a, b in group) for group in intervals):
            return x
    return None


def critical(groups, work):
    """First scale where every second probe can be defeated at the same first reading.

    Fix one interval from each union. In one dimension pairwise intersection
    implies joint intersection. Its onset is therefore a single or pair contact.
    Search the sorted contacts without enumerating tuples of interval choices.
    """
    # No common point is possible before the last union becomes nonempty.
    start = max(min(p.start for p in g) for g in groups.values())
    if (x := common(groups, start)) is not None:
        return start, x
    # A feasible scale bounds the candidates even for many disconnected cells.
    # Use the earliest interval of each union to construct such a bound.
    picked = [min(g, key=lambda p: p.start) for g in groups.values()]
    cap = max(contact(a, b, work) for a, b in combinations(picked, 2))
    groups = {k: [p for p in g if p.start <= cap] for k, g in groups.items()}
    events = {p.start for g in groups.values() for p in g}
    for a, b in combinations(groups.values(), 2):
        events.update(contact(p, q, work) for p, q in product(a, b))
    ordered = sorted(t for t in events if start <= t <= cap)
    left, right = 0, len(ordered) - 1
    while left < right:
        mid = (left + right) // 2
        if common(groups, ordered[mid]) is not None:
            right = mid
        else:
            left = mid + 1
    s = ordered[left]
    x = common(groups, s)
    if x is None:
        raise ArithmeticError("Нет общей точки на критической границе")
    return s, x


def groups_for(game, i, errors):
    groups = {}
    for j in game.axes:
        if j == i:
            continue
        shapes = {}
        for (name, _), points in game.corners.items():
            shapes.setdefault(name, []).append(planar(points, (i, j), game.work, errors))
        items = []
        for a, b in combinations(shapes.values(), 2):
            for p, q in product(a, b):
                game.work.charge()
                poly = simplify((*p, *q))
                items.append(section(poly, game.work))
        groups[j] = items
    return groups


def responses(game, i, groups, scale, x):
    """For each continuation construct two actual fits agreeing on both readings."""
    probes = {
        k: replace(p, error=Q(p.error) * scale) if k in game.menu else p
        for k, p in game.probes.items()
    }
    answers = {}
    for j, group in groups.items():
        p = next(t for t in group if t.start <= scale and t.span(scale)[0] <= x <= t.span(scale)[1])
        rows = simplify(((b,), rhs - a * x - s * scale) for (a, b, s), rhs in p.poly)
        (y,) = witness(rows, 1, game.work)
        obs = {game.menu[i]: x, game.menu[j]: y}
        fits = choices(game.report, probes, game.observed, True, obs, game.work)
        if len(fits) < 2:
            raise ArithmeticError("Не удалось подтвердить порог двух проб")
        answers[game.menu[j]] = {"value": str(y), "fits": dict(list(fits.items())[:2])}
    return {"value": str(x), "answers": answers}


def switching(groups, s, menu):
    """Cover the line by safe intervals valid simultaneously at all smaller scales.

    Since both readout errors grow strictly, an ambiguous first reading at
    any smaller scale is interior to one of these limiting intervals.
    """
    options = []
    for j, g in groups.items():
        left = None
        for a, b in sorted(p.span(s) for p in g if p.start < s):
            if left is None or left < a:
                options.append((left, a, menu[j]))
            left = max(left, b) if left is not None else b
        options.append((left, None, menu[j]))
    edge = None
    decision = []
    while True:
        available = [(b, k) for a, b, k in options if a is None or (edge is not None and a <= edge)]
        b, k = max(available, key=lambda t: (t[0] is None, t[0]))
        if b is None:
            return [*decision, {"probe": k}]
        if edge is not None and b <= edge:
            raise ArithmeticError("Разрыв в правиле выбора второй пробы")
        decision.append({"below": str(b), "probe": k})
        edge = b


def bounds(game, errors, trace):
    fixed, adaptive = {}, {}
    answers = {}
    pending = {}
    for i, key in enumerate(game.menu):
        groups = groups_for(game, i, errors)
        s, x = critical(groups, game.work)
        adaptive[key] = {"scale": str(s), "switch": switching(groups, s, game.menu)}
        if trace:
            answers[key] = responses(game, i, groups, s, x)
        for j, group in groups.items():
            names = " ".join(sorted([key, game.menu[j]]))
            value = str(min(p.start for p in group))
            if value != fixed.setdefault(names, value):
                raise ArithmeticError("Порог фиксированной пары зависит от порядка")
            if trace and i < j:
                pending[i, j] = group
    # A first-probe obstruction below the best fixed threshold already
    # defeats every fixed pair using that probe, in either order.
    extra = {}
    best = max(map(Q, fixed.values()))
    for (i, j), group in pending.items():
        if min(Q(adaptive[game.menu[k]]["scale"]) for k in (i, j)) > best:
            s, x = critical({j: group}, game.work)
            extra[game.menu[i] + " " + game.menu[j]] = responses(game, i, {j: group}, s, x)
    return {
        "fixed": fixed,
        "adaptive": adaptive,
        "obstructions": answers,
        "fixed_obstructions": extra,
    }


def solve(r, probes, observed, limit, families):
    work = Work(limit)
    errors = tuple(Q(p.error) for k, p in probes.items() if k not in observed)
    if len(errors) < 2:
        return {"reason": "Для порога осталось меньше двух проб"}
    if any(families[k].failure for k in r["survivors"]):
        return {"reason": "Неполное покрытие решений"}
    result = {}
    try:
        inner = Game(r, probes, observed, True, work, families)
        outer = Game(r, probes, observed, False, work, families)
        exact = inner.corners == outer.corners
        if len(r["confirmed_compatible"]) >= 2:
            result["upper"] = bounds(inner, errors, True)
        if exact:
            result["lower"] = {**result["upper"], "obstructions": {}, "fixed_obstructions": {}}
        else:
            result["lower"] = bounds(outer, errors, False)
    except Limit as exc:
        result["reason"] = str(exc)
    result["steps"] = work.steps
    return result
