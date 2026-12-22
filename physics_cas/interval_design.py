"""Choose independent scalar probes with certified inner and outer reading intervals."""

from fractions import Fraction as Q
from itertools import combinations

from .enclose_family import Band
from .response_search import plans


def fit(table, values):
    if any(not Band.parse(table[k]["outer"]).contains(y) for k, y in values.items()):
        return "excluded"
    if all(Band.parse(table[k]["inner"]).contains(y) for k, y in values.items()):
        return "compatible"
    return "unresolved"


def gap(a, b):
    return max(a.lo - b.hi, b.lo - a.hi)


def choose(p, table, data):
    training = {name: fit(row, data) for name, row in table.items()}
    active = [name for name in table if training[name] != "excluded"]
    options = [k for k in p.points if k not in data and all(table[a][k] for a in active)]
    distances = {}
    for a, b in combinations(active, 2):
        distances[a + "|" + b] = {
            k: tuple(
                gap(Band.parse(table[a][k][s]), Band.parse(table[b][k][s]))
                for s in ("outer", "inner")
            )
            for k in options
        }
    trials = []
    rank = []
    for cost, keys in plans(p, options):
        certified = {}
        unresolved = []
        for name, by_key in distances.items():
            m = max((by_key[k][0] for k in keys), default=Q(0))
            if m > 0:
                certified[name] = m
            elif any(by_key[k][1] > 0 for k in keys) or any(
                training[t] != "compatible" for t in name.split("|")
            ):
                unresolved.append(name)
        margin = min(certified.values(), default=Q(0))
        rank.append((-len(certified), cost, len(keys), -margin, keys))
        trials.append(
            {
                "points": list(keys),
                "cost": cost,
                "margin": str(margin),
                "separated": len(certified),
                "unresolved": len(unresolved),
            }
        )
    i = min(range(len(rank)), key=rank.__getitem__)
    selected = trials[i]["points"]
    pairs = {}
    for name, by_key in distances.items():
        if any(by_key[k][0] > 0 for k in selected):
            k = max(selected, key=lambda k: by_key[k][0])
            pairs[name] = {"status": "separated", "probe": k, "gap": str(by_key[k][0])}
            continue
        if any(by_key[k][1] > 0 for k in selected) or any(
            training[t] != "compatible" for t in name.split("|")
        ):
            pairs[name] = {"status": "unresolved"}
            continue
        a, b = name.split("|")
        common = {
            k: str(Band.parse(table[a][k]["inner"]).meet(Band.parse(table[b][k]["inner"])).mid)
            for k in selected
        }
        pairs[name] = {"status": "overlap", "readings": common}
    return {
        "active": active,
        "training": training,
        "pairs": pairs,
        "trials": trials,
        "choice": i,
        "selected": selected,
        "separated": trials[i]["separated"],
        "margin": trials[i]["margin"],
    }
