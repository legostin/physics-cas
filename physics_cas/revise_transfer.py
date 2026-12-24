"""Transfer an entire optimum face through one withheld raw reading."""

from fractions import Fraction as Q
from itertools import product

from .contrast import dot
from .latent_lp import add_eq, linear, merge, negate, optimum
from .latent_models import axis
from .repair_fit import unpack
from .revise_models import check


def transform(row, offset, point, directions):
    return tuple(dot(row, d) for d in directions) + (dot(row, point) + offset,)


def forecast(design, x, transfer, rows, cell, directions, proof):
    """Homogenize the optimal set with 1/|f.u| and split both signs explicitly."""
    test = design.future
    r = test.rows[0]
    n = test.n
    size = len(directions) + 1

    def coords(raw):
        return transform(raw + (Q(0),) * (len(cell.point) - n), Q(0), cell.point, directions)

    f = coords(test.missing[2])
    measured = r.project([v for v, _ in r.values])
    signal = transform(negate(measured) + transfer + (Q(0),), x, cell.point, directions)
    noise = [(coords(d), e) for d, (_, e) in zip(r.frame, r.values, strict=True) if e]
    check(len(noise) <= 8, "Не более восьми направлений ошибки на контрольной строке")
    last = axis(size, size - 1)
    results = []
    spans = []
    # If f.u=0, the entire line is allowed only if the remaining equation holds.
    sides = (0, -1, 1) if any(f[:-1]) else ((0,) if not f[-1] else (1 if f[-1] > 0 else -1,))
    signs = [(-1, 1) if any(d[:-1]) else (1 if d[-1] >= 0 else -1,) for d, _ in noise]
    for side in sides:
        for mask in product(*signs):
            faces = [(a + (-b,), Q(0)) for a, b in rows]
            if side:
                faces.append((negate(last), Q(0)))
            else:
                add_eq(faces, last, Q(1))
            add_eq(faces, f, Q(side))
            width = [Q(0)] * size
            for (d, e), s in zip(noise, mask, strict=True):
                signed = tuple(s * v for v in d)
                faces.append((negate(signed), Q(0)))
                width = [a + e * b for a, b in zip(width, signed, strict=True)]
            tag = {"side": side, "signs": list(mask)}
            if not side:
                for sign in (-1, 1):
                    faces.append(
                        (tuple(sign * v - w for v, w in zip(signal, width, strict=True)), Q(0))
                    )
                sol = linear(faces, (Q(0),) * size)
                results.append(tag | sol)
                if "conflict" in sol:
                    if proof:
                        proof.exclusion(faces, sol["conflict"])
                    continue
                if proof:
                    proof.feasible(faces, tuple(map(Q, sol["point"])))
                return {"ranges": [[None, None]], "cells": results}
            bounds = []
            values = []
            for sign in (-1, 1):
                goal = tuple(sign * side * v + w for v, w in zip(signal, width, strict=True))
                rec = optimum(faces, goal)
                if "conflict" in rec:
                    if proof:
                        proof.exclusion(faces, rec["conflict"])
                    results.append(tag | rec)
                    break
                check(Q(rec["point"][-1]) > 0, "Неограниченный оптимальный слой")
                if proof:
                    proof.feasible(faces, tuple(map(Q, rec["point"])))
                    if "dual" in rec:
                        prices = unpack(rec["dual"], len(faces))
                        proof.unique(
                            faces,
                            goal,
                            Q(rec["value"]),
                            [prices.get(j, Q(0)) for j in range(len(faces))],
                        )
                bounds.append(rec)
                values.append(None if "ray" in rec else str(sign * Q(rec["value"])))
            else:
                spans.append(values)
                results.append(tag | {"range": values, "bounds": bounds})
    check(spans or all("conflict" in node for node in results))
    return {"ranges": merge(spans), "cells": results}


def evaluate(design, x, transfer, rows, cell, directions, proof):
    """Compare unconstrained extrapolation with keeping the training tolerance."""
    n = design.source.n
    coeff = (Q(0),) * n + transfer + (Q(0),)
    linear_part = transform(coeff, Q(0), cell.point, directions)
    center = linear_part[-1]
    radius = cell.point[-1] * abs(x)
    limits = []
    results = []
    for sign in (-1, 1):
        goal = tuple(sign * v for v in linear_part[:-1])
        if any(goal):
            rec = linear(rows, goal)
            if proof:
                prices = unpack(rec["dual"], len(rows))
                proof.unique(
                    rows, goal, Q(rec["value"]), [prices.get(j, Q(0)) for j in range(len(rows))]
                )
            limits.append(center + sign * Q(rec["value"]))
            results.append(rec)
        else:
            limits.append(center)
    lo, hi = limits
    original = forecast(design, x, transfer, rows, cell, directions, proof)
    out = {"correction": list(map(str, limits)), "extrema": results, "prediction": original}
    if lo > radius or hi < -radius:
        out["uniform"] = {"ranges": []}
    elif -radius <= lo and hi <= radius:
        out["uniform"] = {"ranges": original["ranges"]}
    else:
        extra = [(linear_part[:-1], radius - center), (negate(linear_part[:-1]), radius + center)]
        out["uniform"] = forecast(design, x, transfer, rows + extra, cell, directions, proof)
    return out
