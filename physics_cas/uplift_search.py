"""Design charged backgrounds that determine all the couplings of a circle lift."""

from math import ceil
from random import Random

import sympy as sp

from .uplift_system import (
    check,
    contradiction,
    dot,
    dual,
    encode,
    linear,
    matrix,
    name,
    polarizations,
    rank,
    read,
    vector,
)


def probes(raw, n):
    check(isinstance(raw, list) and 0 < len(raw) <= 64)
    points = [vector(v, 2 * n) for v in raw]
    check(all(any(v) for v in points) and len(set(points)) == len(points))
    return points


def certificate(rows):
    """A square minor proves the rank, allowing redundant equations."""
    m = matrix(rows)[:, :-1]
    indices = m.T.rref()[1]
    cols = m.rref()[1]
    value = m.extract(indices, cols).det(method="domain-ge")
    check(value != 0)
    return {"rows": list(indices), "columns": list(cols), "determinant": str(value)}


def positive(action):
    return all(sp.Rational(v) > 0 for v in action["minors"])


def alternative(r, answer, free):
    """Prefer changing the interaction with the same positive kinetic form."""
    v = free[-1]
    g, _ = r.split(answer)
    h, _ = r.split(v)
    # ||G^-1 H||_infinity bounds the absolute generalized eigenvalues.
    bound = max(sum(abs(u) for u in line) for line in (g.inv() * h).tolist())
    step = 1 / (1 + 2 * bound) if bound else sp.S.One
    witness = tuple(a + step * b for a, b in zip(answer, v, strict=True))
    check(positive(r.action(witness)))
    return witness


def design(r, train, menu):
    """The first dense trial is often optimal. The fallback spans every quadratic."""
    d = len(r.slots)
    block = r.m + 2
    rows = r.system(train)
    k = rank(rows)
    initial = k
    lower = ceil((d - k) / block)
    if k == d:
        return [], rows, initial, lower
    if menu is None:
        rnd = Random(0)
        for _ in range(4):
            trial = [
                tuple(sp.Integer(rnd.randrange(-2, 3)) for _ in range(2 * r.n))
                for _ in range(lower)
            ]
            new = rows + r.system(trial)
            if rank(new) == d:
                return trial, new, initial, lower
        menu = list(polarizations(r.n))
    chosen = []
    # Maximize the new constraints on each step, with stable tie-breaking.
    while k < d:
        best = k
        pick = None
        for i, point in enumerate(menu):
            extra = list(r.evaluate(point))
            actual = rank(rows + extra)
            if actual > best:
                best = actual
                pick = i
                if best == min(d, k + block):
                    break
        if pick is None:
            break
        chosen.append(menu.pop(pick))
        rows.extend(r.evaluate(chosen[-1]))
        k = best
    return chosen, rows, initial, lower


def analyze(spec):
    r, gram = read(spec)
    t = sp.Matrix(r.twist)
    u = sp.Matrix(dual(r.twist))
    check(gram == 2 * sp.eye(2 * r.n) - 2 * t * t.T + u * u.T)
    all_points = polarizations(r.n)
    full = r.system(all_points)
    train = probes(spec["train"], r.n) if "train" in spec else []
    menu = probes(spec["menu"], r.n) if "menu" in spec else None
    data = {
        "gram": encode(gram.tolist()),
        "twist_norm_squared": str(dot(r.twist, r.twist)),
        "required_rank": gram.rank(),
        "forms": encode(r.basis),
        "parent_fields": r.m,
        "unknowns": [name(q) for q in r.slots],
        "quadratic_tests": len(all_points),
    }
    answer, free = linear(full)
    if answer is None:
        data.update(status="excluded", reason="equations", contradiction=contradiction(full))
        return data, r, None, None
    # With independent active forms the full set must determine every entry.
    check(not free, "Остались свободные параметры полного действия")
    check(all(eq.residual(answer) == 0 for eq in full))
    action = r.action(answer)
    if not positive(action):
        data.update(status="excluded", reason="kinetic", formal=action)
        return data, r, None, None

    data.update(status="recovered", action=action)
    added, rows, start, bound = design(r, train, menu)
    minor = certificate(rows) if rows else {"rows": [], "columns": [], "determinant": "1"}
    final = len(minor["rows"])
    data["design"] = {
        "initial_rank": start,
        "free": len(answer) - start,
        "added": encode(added),
        "rank": final,
        "minor": minor,
        "lower_bound": bound,
        "complete": final == len(answer),
        "minimal": final == len(answer) and len(added) == bound,
    }
    if final == len(answer):
        fitted, null = linear(rows)
        check(fitted == answer and not null)
    witness = None
    if train and start < len(answer):
        subset = r.system(train)
        _, directions = linear(subset)
        witness = alternative(r, answer, directions)
        check(all(eq.residual(witness) == 0 for eq in subset))
        for point in [*added, *all_points]:
            residuals = {
                eq.kind: str(eq.residual(witness))
                for eq in r.evaluate(point)
                if eq.residual(witness) != 0
            }
            if residuals:
                data["competitor"] = {
                    "action": r.action(witness),
                    "test": list(map(str, point)),
                    "difference": residuals,
                }
                break
        check("competitor" in data)
    return data, r, answer, witness
