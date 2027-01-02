"""Prove what a schedule of observations can miss in a plane wave."""

import json
from copy import deepcopy
from fractions import Fraction as Q

from . import lab
from .rescale import rat
from .rosen import number

FORMAT = "physics-cas/beams/1"


def check(ok, message="Проверьте данные задачи о различимости волн"):
    if not ok:
        raise ValueError(message)


def parse(s):
    check(type(s) is dict and s.get("mode") in ("design", "schedule"))
    if s["mode"] == "design":
        check("epsilon" in s and s.keys() <= {"mode", "epsilon", "rate"})
        e = rat(s["epsilon"])
        check(0 < e <= 1, "Нужна амплитуда из (0,1]")
        n = rat(s["rate"]) if "rate" in s else None
        check(n is None or n >= 4, "Нужен масштаб не меньше 4")
        return e, n
    check(s.keys() <= {"mode", "windows", "extra"})
    data = s.get("windows", [])
    check(type(data) is list and len(data) <= 16)
    intervals = []
    for pair in data:
        check(type(pair) is list and len(pair) == 2)
        a, b = map(rat, pair)
        check(0 <= a <= b <= 4, "Каждое окно должно лежать в [0,4]")
        intervals.append((a, b))
    return intervals, number(s.get("extra", 0), 0, 32)


def design(e, n):
    edge = 34 + 2 * e * e
    minimum = int(edge) + 1
    if n is None:
        n = Q(minimum)
    first, last = 2 / (n - 2), 1 / (16 + e * e)
    valid = first < last
    return {
        "status": "certified" if valid else "unresolved",
        "epsilon": str(e),
        "rate": str(n),
        "edge": str(edge),
        "first_integer": minimum,
        "budget_lower_closed": str(first),
        "budget_upper_open": str(last),
        "tuning": ["0", str(first)] if valid else None,
        "scope": "Sufficient inequalities for the smooth gate. Failure does not exclude the physical model.",
    }


def chain(data):
    right = Q(0)
    links = []
    holes = []
    for a, b in sorted(data, key=lambda r: (r[0], -r[1])):
        if b <= right:
            continue
        if right < a:
            holes.append((right, a))
        links.append((a, b))
        right = b
    if right < 4:
        holes.append((right, Q(4)))
    return links, holes


def encoded(xs):
    return [[str(l), str(r)] for l, r in xs]


def schedule(intervals, n):
    """Refine the interval of largest current length per subdivision.

    Place the points only once the final counts are known. For optimality
    pack n+1 disjoint open gaps of the claimed length into the input.
    """
    holes = chain(intervals)[1]
    parts = [1] * len(holes)
    sizes = [b - a for a, b in holes]
    if holes:
        for _ in range(n):
            j = max(range(len(parts)), key=lambda i: sizes[i] / parts[i])
            parts[j] += 1
    times = [
        a + (b - a) * j / k for (a, b), k in zip(holes, parts, strict=True) for j in range(1, k)
    ]
    links, rest = chain(intervals + [(t, t) for t in times])
    witness = max(rest, key=lambda item: item[1] - item[0]) if rest else None
    w = witness[1] - witness[0] if witness else Q(0)
    pack = []
    if w:
        for a, b in holes:
            for j in range(min(n + 1 - len(pack), (b - a) // w)):
                pack.append((a + j * w, a + (j + 1) * w))
        check(len(pack) == n + 1)
    return {
        "status": "blind" if w else "covered",
        "slab": ["0", "4"],
        "missed": encoded(holes),
        "subdivisions": parts,
        "selected": list(map(str, times)),
        "chain": encoded(links),
        "max_gap": str(w),
        "witness": list(map(str, witness)) if witness else None,
        "packing": encoded(pack),
        "scope": "Fixed closed windows plus extra point readings. Exact diagonal test. No adaptive or noisy sampling.",
    }


def study(s):
    params = parse(s)
    r = design(*params) if s["mode"] == "design" else schedule(*params)
    return {"format": FORMAT, "input": deepcopy(s), **r}


def audit(r):
    from .beams_check import verify

    check(type(r) is dict and r.get("format") == FORMAT)
    try:
        check(lab.encode(study(r["input"])) == lab.encode(r), "Отчёт изменён")
        verify(r)
    except (LookupError, TypeError, AttributeError, ArithmeticError) as exc:
        raise ValueError("Повреждённый отчёт о волнах") from exc
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(r)["input"] | extra)


def summary(r):
    print("Статус", r["status"])
    if "rate" in r:
        print("Масштаб", r["rate"], "· достаточное условие n >", r["edge"])
        print("Первое целое n для этой оценки", r["first_integer"])
        if r["tuning"]:
            print("Единственная настройка в (0," + r["tuning"][1] + "]")
        else:
            print("Достаточное условие не выполнено. По этой оценке нельзя исключить модель.")
    elif r["witness"]:
        print("Оптимальные дополнительные моменты", ", ".join(r["selected"]) or "не заданы")
        print("Наименьшая возможная длина самого большого пропуска", r["max_gap"])
        print(
            "В интервале (" + ", ".join(r["witness"]) + ") можно поместить две неразличимые волны"
        )
    else:
        print(
            "Весь интервал покрыт. В модели с заданными осями достаточно одного диагонального луча."
        )


def main(argv):
    from . import beams_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "beams",
        "Расставить измерения и проверить различимость плоских волн",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=beams_lean,
    )
