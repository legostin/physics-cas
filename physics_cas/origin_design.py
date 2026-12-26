"""Regions where one scalar measurement can identify an action in a finite catalogue."""

from collections import defaultdict
from fractions import Fraction as Q

from .coherence_fit import span, union
from .origin_models import check


def exclusive(entries):
    """Sweep open cells and closed endpoints separately, including isolated coincidences."""
    events = defaultdict(lambda: [set() for _ in range(4)])
    members = set()
    for name, part in entries:
        x, y = part["ends"]
        l, r = part["closed"]
        if x is None:
            members.add(name)
        else:
            events[Q(x)][1 if l else 3].add(name)
        if y is not None:
            events[Q(y)][2 if r else 0].add(name)
    regions = defaultdict(list)

    def save(a, b, closed):
        if len(members) == 1:
            regions[next(iter(members))].append(span([a, b], [closed, closed]))

    prev = None
    for z, (outgoing, start, finish, incoming) in sorted(events.items()):
        save(prev, z, False)
        members.difference_update(outgoing)
        members.update(start)
        save(z, z, True)
        members.difference_update(finish)
        members.update(incoming)
        prev = z
    save(prev, None, False)
    return [(k, p) for k, parts in sorted(regions.items()) for p in union(parts)]


def design(items, parts):
    zones = exclusive((k, part) for (k, _), part in zip(items, parts, strict=True))
    result = {"regions": len(zones), "unbounded": 0}
    best = None
    for k, part in zones:
        if None in part["ends"]:
            result["unbounded"] += 1
            continue
        a, b = map(Q, part["ends"])
        if a < b and (best is None or b - a > best):
            best = b - a
            # A conservative closed interval inside the unique region. Even a
            # neighbouring boundary owned by a second model cannot touch it.
            result["widest_finite"] = {
                "model": k,
                "interval": part,
                "center": str((a + b) / 2),
                "radius_sup": str((b - a) / 2),
                "interior": [str((3 * a + b) / 4), str((a + 3 * b) / 4)],
            }
    if len(zones) <= 12:
        result["unique"] = [{"model": k, "interval": part} for k, part in zones]
    return result


def simulate(initial, key):
    check(isinstance(key, str) and initial["retained"] > 1 and key in initial["all"]["targets"])
    proposal = initial["all"]["targets"][key]["design"].get("widest_finite")
    check(proposal, "Нет конечной области положительной ширины для одной модели")
    return {"target": key, "model": proposal["model"], "synthetic": proposal["interior"]}
