"""Check supports, endpoint gains and sparse duals without solving a linear program."""

from dataclasses import replace
from fractions import Fraction as Q

from .contrast import dot
from .index_fit import verify_witness
from .index_models import SHAPES, check, read


def refutation(p, support, shape, rows, core):
    values = {r.name: r for r in rows}
    total = dict.fromkeys(support, Q(0))
    strict = False
    for term in core:
        price = Q(term["price"])
        check(price > 0)
        kind, *label = term["source"]
        open_cut = True
        if kind == "positive":
            row = values[label[0]].left
        elif kind == "pair":
            i, j = label
            check(i.startswith("@") == j.startswith("@"))
            h, l = values[i.removeprefix("@")], values[j.removeprefix("@")]
            ratio = h.lo / l.hi
            if i.startswith("@"):
                ratio *= p.calibration[h.group][0] / p.calibration[l.group][1]
            else:
                check(h.group == l.group)
            if ratio > 1:
                factor = {"monotone": Q(1), "root": ratio**2}.get(shape, ratio)
            else:
                check(shape in ("transition", "root", "linear"))
                factor = ratio if shape == "linear" else ratio**2
            open_cut = shape == "monotone"
            row = [a - factor * b for a, b in zip(h.right, l.left, strict=True)]
        else:
            key = label[0]
            check(key in support)
            row = [Q(0)] * len(p.features)
            if kind == "anchor":
                check(key == p.features[0] and set(p.bounds) & set(support))
                row[0] = Q(1)
            else:
                check(kind in ("min", "max"))
                open_cut = False
                lower, upper = p.bounds[key]
                row[0] = -lower if kind == "min" else upper
                row[p.features.index(key)] = Q(1 if kind == "min" else -1)
        check(term["strict"] is open_cut and list(map(str, row)) == term["row"])
        strict |= open_cut
        for k, v in zip(p.features, row, strict=True):
            if k in total:
                total[k] += v * price
    check(strict and max(total.values()) <= 0, "Не доказано исключение index")


def witness(p, support, shape, rows, fit):
    weights = tuple(Q(fit["weights"][k]) for k in p.features)
    gains = {k: Q(v) for k, v in fit.get("gains_squared", {}).items()}
    check(set(gains) == set(p.calibration))
    for g, (l, h) in p.calibration.items():
        check(l * l <= gains[g] <= h * h)
    for k, w in zip(p.features, weights, strict=True):
        check(w >= 0 and (not w or k in support))
        if k in support and k in p.bounds:
            l, h = p.bounds[k]
            check(weights[0] > 0 and l * weights[0] <= w <= h * weights[0])
    if "coefficients" in fit:
        powers = SHAPES[shape]
        coeff = tuple(map(Q, fit["coefficients"]))
        check(min(coeff) > 0 and list(powers) == fit["powers"])

        def squared(x):
            return min(v * x**k for v, k in zip(coeff, powers, strict=True))

        for r in rows:
            x, u = dot(weights, r.left), dot(weights, r.right)
            scale = gains.get(r.group, 1)
            check(x > 0 and squared(x) <= r.hi**2 * scale and squared(u) >= r.lo**2 * scale)
    else:
        knots = {g: [tuple(map(Q, t)) for t in data] for g, data in fit["squared"].items()}
        verify_witness(rows, shape, weights, knots, gains)


def verify(p, support, shape, rows, fit):
    if fit["status"] == "witness":
        witness(p, support, shape, rows, fit)
    elif fit["status"] == "excluded":
        if "conflict" in fit:
            refutation(p, support, shape, rows, fit["conflict"])
        else:
            g, t = fit["split"], Q(fit["at"])
            l, h = p.calibration[g]
            check(l < t < h)
            for interval, child in zip(((l, t), (t, h)), fit["children"], strict=True):
                check(child["status"] == "excluded")
                verify(
                    replace(p, calibration=p.calibration | {g: interval}),
                    support,
                    shape,
                    rows,
                    child,
                )
    else:
        check(fit["status"] == "unresolved")


def check_report(report):
    p = read(report["input"])
    for model in report["models"].values():
        support, shape = model["support"], model["shape"]
        for phase, rows in (("training", p.train), ("joint", p.train + p.opened)):
            if phase not in model:
                continue
            verify(p, support, shape, rows, model[phase])
            if phase + "_formula" in model:
                witness(p, support, shape, rows, model[phase + "_formula"])
            if phase + "_minimum" in model:
                m = model[phase + "_minimum"]
                for key, field, status in [
                    ("example", "upper", "witness"),
                    ("obstruction", "excluded_through", "excluded"),
                ]:
                    if key not in m:
                        continue
                    l, h = p.bounds[p.minimize]
                    cap = Q(m[field])
                    check(l <= cap <= h and m[key]["status"] == status)
                    trial = replace(p, bounds=p.bounds | {p.minimize: (l, cap)})
                    verify(trial, support, shape, rows, m[key])
