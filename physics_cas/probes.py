"""Learn a static response from heterogeneous projections, with shared errors."""

from fractions import Fraction as Q

import sympy as sp

from . import probe_curves, probe_poles
from .exchange import FORMAT, Run
from .expressions import symbols
from .layered import _number, _row
from .probe_lean import ProbeProof
from .probe_poles import Probe, Row


def _list(values, n, limit):
    if not isinstance(values, list) or not n <= len(values) <= limit:
        raise ValueError(f"Нужно от {n} до {limit} строк")
    return values


def read(data):
    if set(data) != {"channels", "probes"}:
        raise ValueError("Для режима probes нужны только channels и probes")
    spec = data["probes"]
    if not isinstance(spec, dict) or not {"samples"} <= set(spec) <= {
        "samples",
        "degree",
        "max_poles",
        "floor",
        "systematics",
        "queries",
        "curve_error",
        "link",
    }:
        raise ValueError("Проверьте поля probes")
    q = len(symbols(data["channels"]))
    w = len(symbols(spec.get("systematics", [])))
    degree = spec.get("degree", -1)
    limit = spec.get("max_poles", 3)
    floor = Q(_number(spec.get("floor", "0")))
    if (
        not 1 <= q <= 4
        or w > 4
        or type(degree) is not int
        or not -1 <= degree <= 1
        or type(limit) is not int
        or not 0 <= limit <= 4
        or floor < 0
    ):
        raise ValueError("Проверьте каналы, степень и допустимые массы")

    def probe(row):
        z = Q(_number(row[0]))
        if z < 0 or z + floor <= 0:
            raise ValueError("Нужны z ≥ 0 и z + floor > 0")
        return Probe(z, tuple(map(Q, _row(row[1], q))), tuple(map(Q, _row(row[2], q))))

    rows = []
    for raw in _list(spec["samples"], 1, 48):
        _list(raw, 5 + int(w > 0), 5 + int(w > 0))
        lo, hi = map(Q, _row(raw[3:5], 2))
        if lo > hi:
            raise ValueError("Перепутаны границы")
        rows.append(Row(probe(raw), lo, hi, tuple(map(Q, _row(raw[5], w))) if w else ()))
    queries = [probe(_list(r, 3, 3)) for r in _list(spec.get("queries", []), 0, 12)]
    return rows, queries, degree, floor, limit


def solve(data):
    rows, queries, degree, floor, limit = read(data)
    spec = data["probes"]
    proof = ProbeProof()
    out = {"poles": probe_poles.search(rows, queries, degree, floor, limit, proof)}
    if "curve_error" in spec:
        eps = Q(_number(spec["curve_error"]))
        if (
            len(data["channels"]) != 1
            or not queries
            or not 0 < eps < 1
            or any(q.z <= 0 or q.left[0] * q.right[0] != 1 for q in queries)
        ):
            raise ValueError(
                "Для кривой нужны один канал, единичные пробы при z>0 и допуск от 0 до 1"
            )
        out["curve"] = probe_curves.compare(rows, queries, eps, proof)
    if "link" in spec:
        from .probe_link import compare

        out["link"] = compare(rows, spec["link"], proof)
    return Run({"format": FORMAT, "input": data, "sympy": sp.__version__, "probes": out}, proof)


def summary(report):
    r = report["probes"]
    a = r["poles"]
    print(a["status"], "исключены количества полюсов", [v["cap"] for v in a["excluded"]])
    if "cap" in a:
        print("Проверяемый предел", a["cap"], "доказана единственность", a["unique_kernel"])
        for i, f in enumerate(a["forecasts"]):
            print(
                i,
                "свободное направление"
                if f["status"] == "BLIND"
                else f"[{f['low']['value']}, {f['high']['value']}]",
            )
    if "curve" in r:
        curve = r["curve"]
        print("Выпуклая кривая", curve["status"])
        for t in curve.get("tests", []):

            def bounds(k, t=t):
                return [round(float(Q(t[k][s]["outer"])), 7) for s in ("low", "high")]

            print(t["z"], "значение", bounds("direct"), "среднее", bounds("average"))
    if "link" in r:
        print("Постоянный коэффициент при производной", r["link"]["constant"]["status"])
        link = r["link"]
        second = link["second"]
        if "coefficient" in second:
            print("Коэффициенты при z A′ и z² A″/2", second["coefficient"])
            for t in second["holdout"]:
                print(
                    "  z =", t["z"], "прогноз", float(Q(t["prediction"])), "в полосе", t["matches"]
                )
        if "slope" in link:
            slope = link["slope"]
            print(
                "Масштабированный наклон", float(Q(slope["central"])), "в полосе", slope["matches"]
            )
            if slope["excluded"]:
                print(
                    "  Исключено для всего диапазона масс, верхняя граница",
                    float(Q(slope["chord"]["upper"])),
                )
            if "refit" in slope:
                print("  Повторная подгонка по всем данным", slope["refit"]["coefficient"])
