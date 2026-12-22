"""Compile the rounded lattice templates for 027 with directed bounds."""

from fractions import Fraction as Q
from itertools import product
from math import ceil

import sympy as sp

from physics_cas.validated import Interval
from research.probes_checks import experiment

UNIT = 10**8
POINTS = (Q(1, 4), Q(3, 4), Q(8, 5), None)


def pt(x):
    return Interval.point(sp.Rational(x))


def rounded(v):
    lo, hi = map(Q, v.rational())
    value = round((lo + hi) * UNIT / 2)
    if not value - 1 <= lo * UNIT <= hi * UNIT <= value + 1:
        raise ArithmeticError("Ширина округления недостаточна")
    return Q(value, UNIT)


def conformal(x):
    cut = sp.Rational(169, 1000) ** 2 * 4
    b = Interval.root(cut * (cut + 4), 4)
    a = Interval.root(cut, 2)
    w = (a + -b) * (a + b).inverse()
    if x is None:
        dw = b * (a * (a + b) * (a + b)).inverse()
    else:
        c = Interval.root(cut + sp.Rational(x), 2)
        z = (c + -b) * (c + b).inverse()
    for u, v, k in product((705, 759), (-1037, -925), (-840, -442)):
        # Common factor 1/1000 cancels in the normalization.
        base = pt(u) + pt(v) * w + pt(k) * w * w
        if base.lo <= 0:
            raise ArithmeticError("Неположительная нормировка")
        value = -(pt(v) + pt(2 * k) * w) * dw if x is None else pt(u) + pt(v) * z + pt(k) * z * z
        yield rounded(value * base.inverse())


def monopole(x):
    # Extrema of the normalized gluon weight, and both inverse masses squared.
    weights = (Q(528, 528 + 496), Q(564, 564 + 466))
    gluon = (Q(1000, 1170) ** 2, Q(1000, 1088) ** 2)
    quark = (Q(1000, 1299) ** 2, Q(1000, 1225) ** 2)

    def f(u):
        return u if x is None else 1 / (1 + x * u)

    values = [rounded(pt(w * f(g) + (1 - w) * f(q))) for w, g, q in product(weights, gluon, quark)]

    def pad(interval):
        a, b = interval
        return (b - a) ** 2 * x * x / (4 * (1 + a * x) ** 3)

    err = 0 if x is None else max(w * pad(gluon) + (1 - w) * pad(quark) for w in weights)
    return values, Q(ceil(err * UNIT), UNIT)


def lattice(kind, x):
    if kind == "monopole":
        values, pad = monopole(x)
    elif kind == "conformal":
        values, pad = list(conformal(x)), 0
    else:
        raise ValueError("Неизвестная параметризация")
    return [
        "A",
        "slope" if x is None else str(x),
        str(-Q(1, UNIT) - pad),
        str(Q(1, UNIT)),
        list(map(str, values)),
    ]


def pion(kind):
    base = experiment("pion")["probes"]
    rows = [["F", z, l, h] for z, _, _, l, h in base["samples"][1:]]
    factor, lo, hi = base["link"]["slope"]
    rows.append(["F", "slope", f"({Q(lo)})/({factor})", f"({Q(hi)})/({factor})"])
    curves = [lattice(kind, x) for x in POINTS]
    both = [["F", "7/20", "0.609", "0.655"], ["F", "7/10", "0.4319", "0.5175"]]
    return {
        "width": "49/20",
        "denominator": 4,
        "averages": 3,
        "depth": 2,
        "readings": rows + curves[:-1],
        "holdout": curves[-1:],
        "challenge": [lattice(kind, Q(4, 3))],
        "replications": {
            "desy070": both[1:],
            "both": both,
            "dense": both + [lattice(kind, Q(i, 5)) for i in range(1, 10) if i != 8],
            "double": [["F", "7/20", "0.586", "0.678"], ["F", "7/10", "0.3908", "0.562"]],
        },
        **(
            {
                "envelope": ["1.088", "1.299", "2"],
                "queries": [["F", "1/4", "1/100"], ["A", "1", "1/100"], ["F", "3/4", "1/100"]],
                "poles": [
                    [[str(g), m], [str(q), n]]
                    for (g, q), m, n in product(
                        ((528, 496), (564, 466)), ("1.170", "1.088"), ("1.299", "1.225")
                    )
                ],
            }
            if kind == "monopole"
            else {}
        ),
    }


def source(kind):
    import json

    data = pion(kind)
    lines = ["# Study 027. Rebuild from research/relation_inputs.py.", "[relations]"]
    trials = data.pop("replications")
    for k, v in data.items():
        if isinstance(v, list):
            lines.append(k + " = [")
            lines.extend("  " + json.dumps(row) + "," for row in v)
            lines.append("]")
        else:
            lines.append(k + " = " + json.dumps(v))
    lines.append("[relations.replications]")
    lines.extend(k + " = " + json.dumps(v) for k, v in trials.items())
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    from pathlib import Path

    for kind in ("monopole", "conformal"):
        Path(f"examples/relations/{kind}.toml").write_text(source(kind))
