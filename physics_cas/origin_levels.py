"""Import raw atomic observations, never independent boxes for derived predictions."""

from . import levels, levels_models
from .expressions import symbols
from .levels_models import number
from .origin_models import check


def from_levels(parent, cfg):
    check(parent["format"] == levels.FORMAT and parent["status"] in ("forecast", "retained"))
    check(isinstance(cfg, dict) and "atoms" in cfg)
    spec = {k: v.copy() if isinstance(v, dict) else v for k, v in cfg.items() if k != "atoms"}
    a = cfg["atoms"]
    check(isinstance(a, dict) and a.keys() == {"prefix", "source", "ground", "lines"})
    prefix = a["prefix"]
    symbols([prefix])
    model = parent["input"]
    table = levels_models.parse(model)
    bodies = spec["bodies"]
    check(isinstance(bodies, dict) and a["source"] in bodies)
    ground = a["ground"]
    lines = a["lines"]
    check(isinstance(ground, dict) and ground.keys() <= set(table.states))
    check(isinstance(lines, dict) and lines.keys() == table.lines.keys())
    names = ground | lines
    check(all(b in bodies and isinstance(bodies[b], dict) for b in names.values()))
    # Require a unique energy decomposition of each upper level.
    for line in sorted(lines, key=lambda k: table.masses[model["lines"][k][1]]):
        i, j = model["lines"][line]
        check(i in names and j not in names, "Нужен единственный путь от основного состояния")
        lo, hi = table.masses[i], table.masses[j]
        u, v = bodies[names[i]], bodies[lines[line]]
        fresh = prefix + "_" + j
        check(fresh not in bodies)
        bodies[fresh] = {
            k: str((lo * number(u.get(k, 0)) + (hi - lo) * number(v.get(k, 0))) / hi)
            for k in sorted(u.keys() | v.keys())
        }
        names[j] = fresh
    check(set(table.states) <= names.keys())
    for group in ("observations", "targets"):
        spec.setdefault(group, {})
    known = table.observed | table.opened
    for key, r in sorted((model["observations"] | model["targets"]).items()):
        name = prefix + "_" + key
        check(name not in spec["observations"] and name not in spec["targets"])
        entry = {"source": a["source"], "scale": r.get("scale", "1")}
        if "eta" in r:
            entry.update(pair=[names[k] for k in r["eta"]])
        else:
            check("drift" in r, "Поддерживаются только eta и drift")
            entry.update(
                difference=[names[k] for k in r["drift"]], reference=names[model["reference"]]
            )
        if key in known:
            entry["band"] = list(map(str, known[key]))
            spec["observations"][name] = entry
        else:
            spec["targets"][name] = entry
    # Even a state that occurs only through a line had a positive
    # acceleration in levels. Carry that domain through the transfer.
    needed = {names[k] for k in table.states}
    for r in (spec["observations"] | spec["targets"]).values():
        if r["source"] == a["source"]:
            needed.difference_update(r["pair"] if "pair" in r else [r["reference"]])
    if needed:
        table = spec.setdefault("attractive", {})
        old = table.get(a["source"], [])
        symbols(old)
        table[a["source"]] = sorted(needed.union(old))
    return spec
