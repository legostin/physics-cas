"""Generate geometric actions, predict across sectors, and localize their failures."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q

from . import lab
from .calibrate import display
from .coherence_fit import union
from .origin_design import design, simulate
from .origin_fit import compile_trial
from .origin_models import check, parse

FORMAT = "physics-cas/origin/1"


def group(g):
    if not g.axis[0]:
        return "shape" if any(g.powers) else "stationary"
    if all(g.powers):
        return "linked"
    return "partial" if any(g.powers) else "volume"


def score(p, trials, bands, proof):
    bins = defaultdict(list)
    active = set()
    signatures = set()
    calibration = set()
    kept = []
    pure = Counter()
    types = Counter()
    counts = Counter()
    blocked = Counter()
    for k, t in trials.items():
        g = t.model
        cat = group(g)
        types[cat] += 1
        calibration.add(t.signature(bands))
        signatures.add(t.signature(p.tests))
        w, cuts = t.fit(bands)
        failed = {c.name.split(".")[0] for c in cuts[2:] if not c.accepts(Q(1))}
        for why in failed:
            blocked[why] += 1
        if not failed:
            pure[cat] += 1
        if w.empty:
            key = "excluded " + " ".join(w.active())
        else:
            counts[cat] += 1
            kept.append((k, w))
            if not w.right.value:
                role = "zero_only"
            elif not any(c.a for c in t.curves.values()):
                role = "silent"
            elif not any(t.curves[j].a for j in bands):
                role = "hidden"
            else:
                role = "signal"
            key = role + " " + " ".join(w.active())
        bins[key].append(k)

    def projections(items):
        if not items:
            return {}
        best = max(items, key=lambda pair: (pair[1].right.value, not pair[1].right.strict))
        k, w = best
        active.add(k)
        out = {"max": {"model": k, "z": str(w.right.value), "attained": not w.right.strict}}
        targets = {}
        for name in p.targets:
            parts = [trials[m].curves[name].image(v) for m, v in items]
            pieces = union(parts)
            left, right = pieces[0]["ends"][0], pieces[-1]["ends"][1]
            models = []
            for j, edge in enumerate([left, right]):
                included = (pieces[0] if j == 0 else pieces[-1])["closed"][j]
                m = next(
                    m
                    for (m, _), part in zip(items, parts, strict=True)
                    if part["ends"][j] == edge and part["closed"][j] == included
                )
                models.append(m)
                if len(p.targets) <= 4:
                    active.add(m)
            target = {
                "hull": [left, right],
                "closed": [pieces[0]["closed"][0], pieces[-1]["closed"][1]],
                "models": models,
                "components": len(pieces),
            }
            if len(pieces) <= 16:
                target["union"] = pieces
            if len(items) > 1 and name not in bands:
                target["design"] = design(items, parts)
            targets[name] = target
        return out | {"targets": targets}

    retained = projections(kept)
    linked = projections([(k, w) for k, w in kept if group(trials[k].model) == "linked"])
    if len(trials) <= 16 or p.selected:
        active.update(trials)
    else:
        # Show at least one failed or viable example per structural class.
        seen = set()
        for k, t in trials.items():
            cat = group(t.model)
            if cat not in seen:
                active.add(k)
                seen.add(cat)
    return {
        "observed": list(bands),
        "distinct_curves": {"observed": len(calibration), "all": len(signatures)},
        "families": {
            k: {"generated": n, "unit": pure[k], "retained": counts[k]}
            for k, n in sorted(types.items())
        },
        "unit_rejections": dict(sorted(blocked.items())),
        "retained": len(kept),
        "roles": dict(
            sorted(Counter(k.split()[0] for k, vals in bins.items() for _ in vals).items())
        ),
        "all": retained,
        "linked": linked,
        "classes": dict(sorted(bins.items())),
        "examples": {k: trials[k].describe(p, bands, proof) for k in sorted(active)},
    }


def study(spec, *, proof=None):
    p = parse(spec)
    trials = {g.label: compile_trial(p, g) for g in p.catalogue()}
    check(
        trials and (not p.selected or len(trials) == len(p.selected)), "Не найдены выбранные модели"
    )
    initial = score(p, trials, p.observed, proof)
    result = {
        "format": FORMAT,
        "input": spec,
        "count": len(trials),
        "labelled": sum(t.model.count for t in trials.values()),
        "initial": initial,
        "status": "forecast" if initial["retained"] else "inconsistent",
    }
    opened = p.opened.copy()
    if "simulate" in spec:
        key = spec["simulate"]
        item = simulate(initial, key)
        check(key not in opened, "Прогноз уже открыт")
        opened[key] = tuple(map(Q, item["synthetic"]))
        result["simulation"] = item
    if opened:
        after = score(p, trials, p.observed | opened, proof)
        result.update(after=after)
        if initial["retained"]:
            result["status"] = "retained" if after["retained"] else "refuted"
    return result


def observe(parent, data):
    check(isinstance(data, dict) and data)
    spec = parent["input"]
    if data.keys() == {"opened"}:
        existing = spec.get("opened", {})
        check(
            parent["status"] in ("forecast", "retained")
            and isinstance(data["opened"], dict)
            and data["opened"]
            and not existing.keys() & data["opened"].keys()
        )
        return study(spec | {"opened": existing | data["opened"]})
    if data.keys() == {"simulate"}:
        check(not {"opened", "simulate"} & spec.keys())
        return study(spec | data)
    if data.keys() == {"select"}:
        check(not {"select", "simulate"} & spec.keys())
        return study(spec | data)
    check(
        data.keys() == {"overlap"} and not {"opened", "overlap", "simulate"} & spec.keys(),
        "Изменить диапазон можно один раз до открытия контрольных данных",
    )
    return study(spec | data)


def audit(report, *, proof=None):
    r = study(report["input"], proof=proof)
    check(lab.encode(report) == lab.encode(r), "Отчёт origin не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Число моделей", report["count"], "размеченных конфигураций", report["labelled"])
    if "simulation" in report:
        x = report["simulation"]
        print(
            "Синтетическая проба", x["target"], *map(display, x["synthetic"]), "модель", x["model"]
        )
    for key, title in [("initial", "Исходные показания"), ("after", "После проверки")]:
        if key not in report:
            continue
        d = report[key]
        print(title, "совместимых", d["retained"])
        for name, f in d["families"].items():
            print(
                name,
                "всего",
                f["generated"],
                "без ослабления",
                f["unit"],
                "совместимых",
                f["retained"],
            )
        print("Причины отказа при полном отклике", d["unit_rejections"])
        for item in ("all", "linked"):
            if d[item]:
                best = d[item]["max"]
                print(
                    item,
                    "верхняя граница z",
                    display(best["z"]),
                    best["model"],
                    "достижима" if best["attained"] else "предел",
                )
    print("Статус", report["status"])


def main(argv):
    from . import origin_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "origin",
        "Генерация общих геометрических моделей и проверка их следствий",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=origin_lean,
    )
