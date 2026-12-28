"""Single-scale vacuum hypothesis. Search, stability, and a necessary clock test."""

import json
from collections import Counter
from fractions import Fraction as Q
from math import prod

from . import lab, shield
from .contrast import dot
from .levels_models import number
from .mirror_models import parse
from .shield_fourier import Group, rank_set, schemes, search, words
from .shield_modes import check
from .vacuum_series import Box, enclose

FORMAT = "physics-cas/vacuum/1"
UNIT = ((1, 0), (0, 1))
FRAME = [[1, -1], [1, 1]]


def channel(parent, spec):
    if "coupling" in spec:
        z = spec["coupling"]
        check(isinstance(z, list) and len(z) == 2)
        return Box(*map(number, z))
    src = parent["input"]
    field = spec["field"]
    check("geometry" in src and isinstance(field, str) and field in src["geometry"]["slopes"])
    model = parse(src["geometry"] | {"variation": field})
    wraps = parent["response"]["profile"]["wraps"]
    vec = (0, *(prod(wraps[k]) for k in model.sectors))
    z = [dot(vec, row[-1]) for row in model.corners]
    return Box(min(z), max(z))


def first(group):
    # The axial mode (a,0) always survives. A much smaller upper bound
    # follows from the number of orthogonal characters on a diamond.
    for k in range(1, min(17, group.a) + 1):
        if any(group.survives((i, j)) for i in range(k + 1) for j in (k - i, i - k)):
            return k
    raise ValueError("Не найдена первая степень")


def catalogue(parent, spec):
    reg = parent["test"]
    if "frontier" in spec:
        stop = spec["frontier"]
        check(type(stop) is int and 1 <= stop <= 10)
        groups = []
        trials = 0
        for d in range(1, stop + 1):
            reached = words(UNIT, d)
            lower = len(rank_set(reached, d))
            found, count = search([p for p in reached if any(p)], lower, 128)
            check(found and found[0].order == lower)
            trials += count
            groups.extend(found)
        return groups, trials
    if "budget" in spec:
        cap = spec["budget"]
        check(type(cap) is int and 1 <= cap <= 32)
        pool = [g for n in range(1, cap + 1) for g in schemes(n)]
        kept = [g for g in pool if first(g) > reg["degree"]]
        check(kept and len(kept) <= 160, "Проверьте число групп в пределах бюджета")
        return kept, len(pool)
    return [Group.parse(reg["scheme"])], 1


def symmetry(group, interval, demand):
    """Exact permutation checks on the sector phases, before any expansion."""
    pts = set(group.nodes())
    check(len(pts) == group.order and all(((-x) % 1, (-y) % 1) in pts for x, y in pts))
    shift = (0, Q(1, 2)) if interval.lo > 0 else (Q(1, 2), 0)
    info = {"positive_fourier": shift in pts, "all_scales": "open"}
    if all((x, (-y) % 1) in pts for x, y in pts):
        info.update(independent_reflection=True)
        if demand is not None and demand > 1:
            info["all_scales"] = "clock"
    for sign in (1, -1):
        if pts == {(Q(k, 8), Q(3 * k * sign, 8) % 1) for k in range(8)}:
            info["octagon"] = sign
            if interval.absolute().lo ** 2 >= 2:
                info["all_scales"] = "saddle"
    return info


def assess(group, interval, limit, demand):
    info = symmetry(group, interval, demand)
    data = enclose(group, first(group), interval, limit, demand)
    results = {p["test"] for p in data["cells"]}
    if info["positive_fourier"]:
        check("saddle" not in results and all(c.get("sign", -1) == -1 for c in data["cells"]))
    result = next(iter(results)) if len(results) == 1 else "mixed"
    rejected = results <= {"saddle", "clock"} or info["all_scales"] != "open"
    if info["all_scales"] == "saddle":
        check(results <= {"saddle", "open"})
    if info["all_scales"] == "clock":
        check("passes" not in results)
    return (
        {
            "scheme": group.record(),
            "copies": group.order,
            "test": result,
            "status": "refuted" if rejected else "unresolved",
        }
        | info
        | data
    )


def study(spec):
    check(
        isinstance(spec, dict)
        and {"source", "limit"}
        <= spec.keys()
        <= {"source", "field", "coupling", "limit", "budget", "frontier"}
        and ("coupling" in spec) != ("field" in spec)
        and not {"budget", "frontier"} <= spec.keys()
    )
    parent = shield.study(spec["source"])
    check(
        parent["status"] == "cancelled"
        and "changes" not in parent["input"]
        and parent["response"]["frame"] == FRAME
        and parent["response"]["harmonics"] == list(map(list, UNIT))
        and "ratio" not in parent["input"].get("probe", {}),
        "Нужны две канонические гармоники и групповая схема без внешнего предела частот",
    )
    if "probe" in parent["input"]:
        check(parent["input"]["geometry"]["variation"] == "alpha")
    interval = channel(parent, spec)
    limit = number(spec["limit"])
    check(1 < interval.absolute().lo and limit > 0 and (interval.absolute().hi + 1) * limit**2 <= 1)
    demand = Q(parent["clock"]["demand"]) if "clock" in parent else None
    groups, trials = catalogue(parent, spec)
    results = [assess(g, interval, limit, demand) for g in groups]
    return {
        "format": FORMAT,
        "input": spec,
        "coupling": interval.record(),
        "demand": str(demand) if demand is not None else None,
        "tried": trials,
        "counts": dict(sorted(Counter(r["test"] for r in results).items())),
        "groups": results,
        "status": "refuted" if all(t["status"] == "refuted" for t in results) else "unresolved",
    }


def generate(parent, request):
    check(
        parent.get("format") == shield.FORMAT
        and isinstance(request, dict)
        and "source" not in request
    )
    return study({"source": parent["input"]} | request)


def observe(parent, extra):
    check(isinstance(extra, dict) and extra.keys() == {"limit"})
    return study(parent["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не воспроизводится тест единой шкалы")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Диапазон связи", *report["coupling"], "граница масштаба", report["input"]["limit"])
    print("Групп", len(report["groups"]), "седло", report["counts"].get("saddle", 0))
    print("Не проходят по кривизне", report["counts"].get("clock", 0))
    print("Проходят необходимый тест на всём интервале", report["counts"].get("passes", 0))
    print("Итог для указанной модели", report["status"])


def main(argv):
    from . import spectral_cli, vacuum_lean

    return spectral_cli.main(
        argv,
        "vacuum",
        "Общая шкала вакуумной энергии, устойчивость и кривизна сигнала",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=vacuum_lean,
    )
