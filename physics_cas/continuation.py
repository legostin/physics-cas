"""Search analytic continuations and derive constraints on integral kernels."""

import json
from fractions import Fraction as Q

import sympy as sp

from .conformal import Map
from .continuation_fit import Reading, Region, fit, inspect
from .exchange import FORMAT, Run
from .lab import encode
from .layered import _number, _row
from .probes import _list
from .scale_laws import generate


def integer(spec, key, default, low, high):
    v = spec.get(key, default)
    if type(v) is not int or not low <= v <= high:
        raise ValueError(f"Проверьте {key}")
    return v


def grammar(spec):
    laws = list(
        generate(
            integer(spec, "denominator", 4, 1, 8),
            integer(spec, "averages", 3, 0, 5),
            integer(spec, "depth", 2, 0, 6),
        )
    )
    if len(laws) > 128:
        raise ValueError("Слишком много вариантов")
    return laws


def read(spec):
    required = {"cut", "span", "extent", "profiles", "readings"}
    if not isinstance(spec, dict) or not required <= set(spec) <= required | {
        "averages",
        "depth",
        "denominator",
        "subdivide",
        "extend",
        "steps",
    }:
        raise ValueError("Проверьте поля continuation")
    cut, span, extent = (Q(_number(spec[k])) for k in ("cut", "span", "extent"))
    limit = Q(_number(spec.get("extend", spec["extent"])))
    if min(cut, span, extent) <= 0 or limit < extent or ("steps" in spec and limit == extent):
        raise ValueError("Проверьте область продолжения")
    depth = integer(spec, "subdivide", 2, 0, 6)
    steps = integer(spec, "steps", 12, 1, 24)
    data = _list(spec["profiles"], 1, 16)
    size = len(_list(data[0], 1, 7))
    profiles = tuple(tuple(map(Q, _row(r, size))) for r in data)
    mapping = Map(cut, span)
    for p in profiles:
        mapping.normalized(p)
    readings = []
    for row in _list(spec["readings"], 1, 32):
        _list(row, 4, 5)
        x = None if row[1] == "slope" else Q(_number(row[1]))
        if row[0] not in ("F", "A") or (
            x is not None and (x < 0 or (row[0] == "A" and x > extent))
        ):
            raise ValueError("Неверный канал или аргумент вне области")
        lo, hi = map(Q, _row(row[2:4], 2))
        c = Q(_number(row[4])) if len(row) == 5 else None
        if lo > hi or (c is not None and not lo < c < hi):
            raise ValueError("Неверные границы или центр")
        readings.append(Reading(row[0] == "A", x, lo, hi, c))
    return mapping, profiles, readings, extent, limit, depth, steps


def _range(region, base, limit, steps, depth):
    """Feasibility is monotone because the free tail may always start earlier."""
    left, good = region.extent, base
    right, bad = (
        limit,
        fit(Region(region.map, region.profiles, region.law, limit, region.rows), depth),
    )
    if bad["status"] == "WITNESS":
        return {"through": str(limit), "witness": bad}
    if bad["status"] == "UNRESOLVED":
        return {"through": str(left), "witness": good, "unknown": str(limit)}
    for _ in range(steps):
        mid = (left + right) / 2
        answer = fit(Region(region.map, region.profiles, region.law, mid, region.rows), depth)
        if answer["status"] == "WITNESS":
            left, good = mid, answer
        elif answer["status"] == "EXCLUDED":
            right, bad = mid, answer
        else:
            break
    return {"through": str(left), "witness": good, "fails": str(right), "exclusion": bad}


def search(spec, proof=None, saved=None):
    mapping, profiles, rows, extent, limit, depth, steps = read(spec)
    results = {}
    for law in grammar(spec):
        region = Region(mapping, profiles, law, extent, rows)
        name = law.name()
        result = fit(region, depth) if saved is None else saved[name]["fit"]
        inspect(region, result, depth)
        if proof is not None:
            proof.region(region, result)
        item = {
            "law": law.describe(),
            "join": str(region.end),
            "tail_at": list(map(str, region.tail)),
            "fit": result,
        }
        if limit > extent and result["status"] == "WITNESS":
            block = (
                _range(region, result, limit, steps, depth)
                if saved is None
                else saved[name]["extension"]
            )
            left = Q(block["through"])
            if not extent <= left <= limit:
                raise ValueError("Отрезок вне поиска")
            for k, key, status in (
                ("through", "witness", "WITNESS"),
                ("fails", "exclusion", "EXCLUDED"),
            ):
                if k not in block:
                    continue
                stop = Q(block[k])
                if k == "fails" and not left < stop <= limit:
                    raise ValueError("Перепутаны границы продолжения")
                trial = Region(mapping, profiles, law, stop, rows)
                evidence = block[key]
                inspect(trial, evidence, depth)
                if evidence["status"] != status:
                    raise ValueError("Не подтверждена граница продолжения")
                if proof is not None:
                    proof.region(trial, evidence)
            if left < limit and "fails" not in block and block.get("unknown") != str(limit):
                raise ValueError("Не хватает верхней границы")
            item["extension"] = block
        results[name] = item
    return results


def solve(data):
    from .continuation_lean import ContinuationProof

    proof = ContinuationProof()
    if set(data) == {"kernel"}:
        from .kernel import synthesize

        key, result = "kernel", synthesize(data["kernel"], proof)
    else:
        key, result = "continuation", search(data["continuation"], proof)
    return Run({"input": data, "format": FORMAT, "sympy": sp.__version__, key: result}, proof)


def audit(path):
    report = json.loads(path.read_text(encoding="utf-8"))
    try:
        from .kernel import synthesize

        if report["format"] != FORMAT or set(report["input"]) not in ({"continuation"}, {"kernel"}):
            raise ValueError("Нужен отчёт continuation или kernel")
        key = next(iter(report["input"]))
        saved = report[key]
        fn = search if key == "continuation" else synthesize
        calculated = fn(report["input"][key], saved=saved)
        if encode(saved) != encode(calculated):
            raise ValueError("Изменён состав моделей")
        return report
    except (KeyError, IndexError, AttributeError, ZeroDivisionError, TypeError) as exc:
        raise ValueError("Неполный отчёт continuation") from exc


def summary(report):
    if "kernel" in report:
        k = report["kernel"]
        print("Прошли фильтры", k["compatible"])
        print("Полиномиальное ядро", k["polynomial"]["status"], k["polynomial"].get("degree"))
        for x, edges in k.get("predictions", {}).items():
            print("A", x, edges["low"]["outer"], edges["high"]["outer"])
        if (comp := k.get("comparison")) and (best := comp["selected"]):
            print("Наибольший зазор", best, comp["monopole"][best]["gap"])
            for i, decision in enumerate(comp["omit_reading"]):
                print("Без строки", i, decision["status"])
        return
    models = report["continuation"]
    print(
        "Программ",
        len(models),
        "исключено",
        sum(p["fit"]["status"] == "EXCLUDED" for p in models.values()),
    )
    for name, p in models.items():
        r = p["fit"]
        if r["necessary"]["kind"] == "EMPTY":
            continue

        def fmt(x):
            return f"{float(Q(x)):.9g}"

        high = r.get("sufficient")
        print(
            name,
            r["status"],
            "множитель",
            fmt(r["necessary"]["bound"]),
            fmt(high["factor"]) if high else "?",
        )
        if "extension" in p:
            b = p["extension"]
            print(
                "  совместимо до",
                fmt(b["through"]),
                "исключено при",
                fmt(b["fails"]) if "fails" in b else "—",
            )
