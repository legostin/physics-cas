"""Compile a local static spherical mass shell into shared channels.

ds² = -A dt² + dr²/H + r² dΩ², K = H/A, C_i = H (m_i/m_i∞)².
w=(du/dφ)² = ε K - u² H - b C_i. Light has b=0.
"""

from .bridge_models import num


def expand(spec):
    from .resolve_models import check

    check(set(spec) <= {"shell", "data", "budget", "probes"} and "data" in spec)
    s = spec["shell"]
    check(isinstance(s, dict) and set(s) == {"u", "box"})
    check(isinstance(s["box"], list) and len(s["box"]) == 2)
    lo, hi = map(num, s["box"])
    u = num(s["u"])
    check(
        0 < lo < hi and u > 0 and max(u.numerator, u.denominator) <= 10**6,
        "Нужны положительный радиус и явные положительные границы коэффициентов",
    )
    names = ["H", "K", "CA", "CB"]
    channels = {name: name for name in names}
    for kind in ("light", "A", "B"):
        channels[kind] = f"e*K-({u})^2*H" + ("" if kind == "light" else f"-b*C{kind}")
    rows = [[f"bound{x}", x, ["0", "0"], str((hi + lo) / 2), str((hi - lo) / 2)] for x in names]
    for key in ("data", "probes"):
        check(isinstance(spec.get(key, []), list))
        for row in spec.get(key, []):
            check(isinstance(row, list) and len(row) == 5)
            _label, kind, x, y, w = row
            check(kind in ("light", "A", "B") and isinstance(x, list) and len(x) == 2)
            e, b = map(num, x)
            check(e > 0 and (b == 0 if kind == "light" else b > 0), "Проверьте ε и b")
            if key == "data":
                check(num(y) >= num(w), "Интервал квадрата наклона должен быть неотрицательным")
                rows.append(row)
            else:
                check(
                    e * lo >= (u * u + b) * hi,
                    "Для будущей орбиты требуется доступность во всём исходном диапазоне",
                )
    return {
        "parameters": names,
        "anchors": [f"bound{x}" for x in names],
        "nuisance": ["H", "K"],
        "variables": ["e", "b"],
        "channels": channels,
        "data": rows,
        "probes": spec.get("probes", []),
        "budget": spec.get("budget", 1),
        "effects": {
            "composition": ["CB-CA", "CA"],
            "reference": ["CA-H", "H"],
            "reciprocal": "K-1",
        },
    }
