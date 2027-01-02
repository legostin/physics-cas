"""A robust, projection-by-projection test for two varying plane waves."""

import json
from fractions import Fraction as Q

from . import copy_algebra as alg
from . import crossing_plan, group_bands, lab
from .copy_algebra import check
from .copy_summary import interval
from .rescale import rat

FORMAT = "physics-cas/crossing/1"
BACKGROUND = ("xz", "yz", "zz")
PROFILES = {"plus": "u", "minus": "v"}
CHANNELS = (*PROFILES, *BACKGROUND)
CUTS = ("free", "plus", "minus", "pure")
SCOPE = (
    "Planar free spin two in a fixed flat frame. The two Maxwell squares share one "
    "nonzero scalar. The rank-three construction assumes square roots in the differential "
    "field. Tolerance is independent on the real and imaginary channel readings."
)


def parts(v):
    if type(v) is dict:
        check(v and v.keys() <= {"re", "im"}, "Ожидаются re и/или im")
        return [(k, interval(v[k])) for k in ("re", "im") if k in v]
    if type(v) is list:
        check(len(v) == 2, "Для комплексного канала укажите [Re, Im]")
        return [("re", interval(v[0])), ("im", interval(v[1]))]
    return [("re", interval(v)), ("im", (Q(0), Q(0)))]


def from_tensor(data):
    q = alg.tensor(data)
    p = q[0][0] - q[1][1]
    r = 2 * alg.I * q[0][1]
    return dict(
        zip(
            CHANNELS,
            ((p - r) / 4, (p + r) / 4, q[0][2], q[1][2], q[2][2]),
            strict=True,
        )
    )


def rows(data):
    check(type(data) is dict and data.keys() <= {"readings", "slack"})
    raw = data.get("readings")
    check(type(raw) is list and raw, "Нужен непустой массив readings")
    for index, obj in enumerate(raw):
        check(type(obj) is dict and obj)
        sites = {k: rat(obj[k]) for k in ("u", "v") if k in obj}
        names = obj.keys() - sites.keys()
        matrix = "electric" in names
        if matrix:
            check(names <= {"electric", "magnetic"}, "Задайте матрицу или каналы отдельно")
            given = from_tensor(obj)
        else:
            check(names and names <= set(CHANNELS), "Неизвестный канал")
            given = {k: obj[k] for k in names}
        for k in CHANNELS:
            if k not in given:
                continue
            if k in PROFILES:
                axis = PROFILES[k]
                check(axis in sites, f"Для {k} нужна координата {axis}")
                site = sites[axis]
            else:
                site = Q(0)
            if matrix:
                bands = [(t, (Q(x), Q(x))) for t, x in zip(("re", "im"), alg.pair(given[k]))]
            else:
                bands = parts(given[k])
            for t, (lo, hi) in bands:
                yield (k, t, site, lo, hi, index)


def grouped(items, mode):
    keys = [(k, t, Q(0) if k == mode else s) for k, t, s, *_ in items]
    ranges = [(lo, hi) for _, _, _, lo, hi, _ in items]
    fixed = {key: Q(0) for key in keys if mode == "pure" and key[0] in BACKGROUND}
    return keys, ranges, fixed


def missing(items):
    seen = {(k, t) for k, t, *_ in items}
    return [f"{k}.{t}" for k in BACKGROUND for t in ("re", "im") if (k, t) not in seen]


def evaluate(data, proof=None):
    items = list(rows(data))
    slack = rat(data.get("slack", 0))
    check(slack >= 0, "Дополнительная погрешность не может быть отрицательной")
    if proof is None:
        proof = {c: group_bands.solve(*grouped(items, c)) for c in CUTS}
    check(type(proof) is dict and proof.keys() == set(CUTS))
    a, b, c, e = (group_bands.certify(*grouped(items, k), proof[k]) for k in CUTS)
    motion = min(b, c)
    upper = min(motion, e)
    absent = missing(items)
    if slack < a:
        status = "inconsistent"
    elif slack >= motion:
        status = "motion_open"
    elif slack < e:
        status = "excluded"
    else:
        status = "forecast" if absent else "zero_allowed"
    return {
        "format": FORMAT,
        "input": data,
        "scope": SCOPE,
        "bands": [[k, t, str(s), str(lo), str(hi), idx] for k, t, s, lo, hi, idx in items],
        "proof": proof,
        "slack": str(slack),
        "missing": absent,
        "motion_limit": str(motion),
        "window": {"closed": str(a), "open": str(upper)} if a < upper else None,
        "status": status,
        "if_pair": {k: ["0", "0"] for k in BACKGROUND} if a <= slack < motion else None,
    }


def study(data):
    if type(data) is dict and data.get("mode") == "schedule":
        return crossing_plan.run(data)
    return evaluate(data)


def audit(row):
    check(type(row) is dict and row.get("format") == FORMAT)
    try:
        if row["input"].get("mode") == "schedule":
            check(lab.encode(crossing_plan.run(row["input"])) == lab.encode(row))
            return row
        check(type(row["proof"]) is dict)
        check(lab.encode(evaluate(row["input"], row["proof"])) == lab.encode(row))
    except (TypeError, LookupError, ArithmeticError, AttributeError) as exc:
        raise ValueError("Повреждённый отчёт о встречных волнах") from exc
    return row


def replay(path):
    row = audit(json.loads(path.read_text()))
    check(lab.encode(study(row["input"])) == lab.encode(row), "Повторный расчёт дал другой ответ")
    return row


def observe(row, extra):
    data = audit(row)["input"]
    if data.get("mode") == "schedule":
        check(type(extra) is dict and extra.keys() == {"probes"})
        check(type(extra["probes"]) is list and extra["probes"])
        return study(data | {"probes": data["probes"] + extra["probes"]})
    check(type(extra) is dict and extra and extra.keys() <= {"readings", "slack"})
    new = extra.get("readings", [])
    check(type(new) is list and (new or "slack" in extra))
    return study(data | extra | {"readings": data["readings"] + new})


def summary(row):
    if row["input"].get("mode") == "schedule":
        return crossing_plan.summary(row)
    window = row["window"]
    if window is None:
        print("Нет погрешности, при которой этот тест исключит модель.")
    else:
        print(
            f"Исключение при дополнительной погрешности в [{window['closed']}, {window['open']})."
        )
    print(
        {
            "inconsistent": "Измерения противоречат исходной модели свободных плоских волн.",
            "motion_open": "Один из профилей может быть постоянным. Критерий неприменим.",
            "excluded": "Два поля с общим знаменателем исключены.",
            "forecast": "Два поля с общим знаменателем предсказывают нулевой продольный столбец.",
            "zero_allowed": "Продольный столбец может быть нулевым. Критерий не исключает два поля.",
        }[row["status"]]
    )
    if row["if_pair"] and row["missing"]:
        print("Непроверенные компоненты", ", ".join(row["missing"]))


def main(argv):
    from . import crossing_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "crossing",
        "Проверка общего знаменателя для встречных волн по интервальным измерениям",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=crossing_lean,
    )
