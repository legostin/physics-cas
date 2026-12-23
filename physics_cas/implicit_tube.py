"""Transfer uncertain cylindrical geometry and check a single physical witness."""

from fractions import Fraction as Q

from . import tube, tube_mix
from .bridge_models import num
from .enclose_family import Band
from .implicit_models import check
from .tube_models import forecast, profile


def compile_inputs(spec):
    source = spec["tube"]
    check(isinstance(source, dict) and "opened" not in source and "variables" not in spec)
    r = tube.study(source)
    check(r["status"] == "certified", "Нужна подтверждённая геометрия tube")
    fit = r["fits"][str(source["degree"])]
    box = tuple(map(Band.parse, fit["box"]))
    point = list(map(Q, fit["point"]))
    particular = tuple(Band(v, v) for v in point)
    values = {}
    axis = []
    data = {k: v for k, v in spec.items() if k != "tube"}
    data["variables"] = ["w", "z"]
    for group in ("train", "probes"):
        rows = []
        check(isinstance(spec.get(group, []), list))
        for row in spec.get(group, []):
            check(isinstance(row, list) and len(row) == 4 and isinstance(row[0], str))
            name, q, radius, z = row
            q, radius = num(q), num(radius)
            check(q > 0 and radius >= 0)
            if not radius:
                if group == "train":
                    axis.append(name)
                values[name] = Q(1)
                w = ["1", "1"]
            else:
                bounds = forecast(box, q, radius)
                check(bounds, "Нужна более точная геометрия для переноса")
                w = bounds["electric"]
                values[name] = Q(forecast(particular, q, radius)["electric"][0])
            rows.append([name, w, z])
        data[group] = rows
    check(len(axis) == 1, "Для калибровки нужна ровно одна обучающая строка на оси")
    return data, {
        "axis": axis[0],
        "witness_w": {k: str(v) for k, v in values.items()},
        "fit": fit["point"],
    }


def includes(a, g, w, z):
    """On the axis-connected branch, test containment without rounding radicals."""
    vertex = g * w / (2 * a)

    def residual(x):
        return (1 - a) * g + (a / g) * x * x - w * x

    if a < Q(1, 2):
        return z.lo <= vertex and residual(z.lo) >= 0 >= residual(min(vertex, z.hi))
    return z.hi >= vertex and residual(max(vertex, z.lo)) <= 0 <= residual(z.hi)


def diagnose(p, geometry, models):
    # Interpret only after blind enumeration. An interval solution on
    # independent w rows alone need not correspond to one common profile.
    matches = [k for k, m in models.items() if m["lhs"] == [1, 1] and m["rhs"] == [[0, 0], [0, 2]]]
    if not matches:
        return {"status": "excluded" if p.degree >= 2 else "outside_library"}
    key = matches[0]
    w = {name: Q(v) for name, v in geometry["witness_w"].items()}
    gain = p.train[geometry["axis"]][-1]
    c, d = map(Band.parse, models[key]["training"]["bounds"])
    bound = (d * gain).meet(tube_mix.UNIT)
    if bound:
        bound = bound.meet(tube_mix.ONE - c * tube_mix.reciprocal(gain))
    out = {"model": key, "gain": gain.show(), "status": "unresolved"}
    if not bound:
        return out | {"status": "excluded"}
    out["fraction_outer"] = bound.show()
    g = gain.mid
    f = profile(list(map(Q, geometry["fit"])))
    candidates = sorted(p.train, key=lambda name: (-abs(p.train[name][-1].mid / g - 1), name))
    for name in candidates:
        h = p.train[name][-1].mid / g
        row = {"electric": [str(w[name])] * 2}
        trial = tube_mix.screen({"outer": row, "point": row}, Band(h * h, h * h), h * h, f)
        if trial["status"] != "witness":
            continue
        a = Q(trial["electric_fraction"])
        if not all(includes(a, g, w[k], v[-1]) for k, v in p.train.items()):
            continue
        check(bound.contains(a))
        out.update(
            status="witness",
            point={
                "gain": str(g),
                "electric_fraction": str(a),
                "coefficients": [str((1 - a) * g), str(a / g)],
                "branch": trial["branch"],
                "from": name,
            },
        )
        if p.opened:
            checks = {k: includes(a, g, w[k], v[-1]) for k, v in p.opened.items()}
            out["control"] = {
                "rows": checks,
                "frozen": "witness" if all(checks.values()) else "excluded",
            }
        break
    return out
