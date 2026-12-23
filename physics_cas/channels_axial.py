"""Convert a duality prediction into an unlabelled characteristic polynomial."""

import sympy as sp

from . import duality
from .channels_inverse import check

P = "(x^2-2*x^3+e^2*x^4-k)"


def spectrum(law):
    b, c, g, h = (law[k] for k in ("b", "c", "g", "h"))
    mid = f"(w^2+{b}+{c}*e^2*x^2-{h}*x/2)"
    return {
        "variables": ["x", "e", "w", "k"],
        "axis": "x",
        "anchor": ["1/4", "0", "2", "0"],
        "trace": f"2*{P}*{mid}",
        "determinant": f"{P}^2*({mid}^2-x^2*({h}^2/4+{g}*e^2*w^2))",
    }


def patch(name, mode, ell, rate="1"):
    w2 = ell * (ell + 1) - 2
    return {
        "name": name,
        "point": {
            "e": "sqrt(" + mode["charge_squared"] + ")",
            "w": f"sqrt({w2})",
            "k": mode["lambda"],
        },
        "rate": rate,
        "span": mode["well"],
        "single": ell == 1,
    }


def compile_parent(data):
    check(
        isinstance(data, dict)
        and {"duality", "pair", "branch"} <= set(data) <= {"duality", "pair", "branch", "length"}
    )
    source = duality.study(data["duality"])
    pair = data["pair"]
    check(isinstance(pair, list) and len(pair) == 2 and all(type(i) is int for i in pair))
    group = source["pairs"].get("_".join(map(str, pair)), [])
    selected = [p for p in group if p["source"]["branch"] == data["branch"] and "blind" in p]
    check(len(selected) == 1, "Выберите рациональную пару из duality")
    row = selected[0]
    a, b = row["source"], row["target"]
    model = spectrum(source["recovery"]["selected"])
    if "length" in data:
        n = data["length"]
        check(row["t"] == "1" and type(n) is int and 2 <= n <= 24)
        patches = [patch(f"l{i}", a, i) for i in range(1, n + 1)]
        known = [r["name"] + ".a" for r in patches]
    else:
        check(min(pair) >= 2)
        patches = [
            patch("left", a, pair[0]),
            patch("right", b, pair[1], str(1 / sp.Rational(row["frequency_ratio"]))),
        ]
        known = ["left.a", "left.b", "right.a"]
    return model, {"speed": P, "patches": patches, "known": known}, row
