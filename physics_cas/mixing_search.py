"""Optional floating-point discovery of separating contrasts. Never used for verification."""

import argparse
import json
import math
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from . import lab
from .mixing_bounds import hardest, scenario
from .mixing_cover import Cut, balance, check, refine, split, verify


def propose(table, jump, energy, speed, u, v, samples=129):
    """Maximize a sampled lower bound on contrast minus quadrature response.

    At each iteration add the most adverse rank-one matrix found by eigensolving.
    Only the rationally balanced weights survive this step.
    """
    import numpy as np
    from scipy.optimize import linprog

    size = len(table)
    t = np.array([float(r.t) for r in table])
    signs = np.array([r.side for r in table])
    bounds = np.array([float(r.side * r.y - speed * r.width) for r in table])
    a, b = math.tau * float(u), math.tau * float(v)
    zero = np.zeros((size, 2))
    basis = lambda f: np.array([np.cos(f * t), np.sin(f * t)]).T / f
    x = np.hstack([basis(a), zero])
    y = np.hstack([zero, basis(b)])

    def outer(x, y):
        return np.einsum("ik,il->ikl", x, y) * (float(energy) / 2)

    # Reversing q absorbs the other sign of the off-diagonal coefficient.
    theta = np.linspace(0, math.pi, samples)[:, None, None, None]
    mats = np.cos(theta) * (outer(x, x) - outer(y, y)) + np.sin(theta) * (outer(x, y) + outer(y, x))
    keys = sorted({r.group for r in table})
    groups = np.array([[r.group == g for r in table] for g in keys]) * signs
    equal = [np.ones(size), signs, t * signs]
    if jump is None:
        equal.extend(groups[:-1])
    k = len(keys) if jump else 0
    eq = np.column_stack([equal, np.zeros((len(equal), k + 1))])
    rhs = [1] + [0] * (len(equal) - 1)
    limits = []
    if k:
        limits.extend(np.column_stack([groups, -np.eye(k), np.zeros(k)]))

    def add(loss):
        limits.append(np.r_[loss - bounds, np.full(k, float(jump or 0)), 1.0])

    add(np.zeros(size))
    for _ in range(100):
        res = linprog(
            np.r_[np.zeros(size + k), -1.0],
            A_ub=limits,
            b_ub=np.zeros(len(limits)),
            A_eq=eq,
            b_eq=rhs,
            bounds=[(0, 1)] * (size + k) + [(None, None)],
        )
        if not res.success:
            return None
        w = res.x[:size] * signs
        values, vectors = np.linalg.eigh(np.einsum("i,jikl->jkl", w, mats))
        i = values[:, -1].argmax()
        risk = values[i, -1]
        gap = res.x[:size] @ bounds - risk - sum(res.x[size:-1]) * float(jump or 0)
        if abs(gap + res.fun) < 1e-7 or gap > 10 or res.fun > 0:
            break
        p = vectors[i, :, -1]
        add(signs * np.einsum("i,kij,j->k", p, mats[i], p))
    support = [j for j in range(size) if abs(w[j]) > 1e-8]
    if len(support) < 2:
        return None
    lo = min(support, key=lambda i: table[i].t)
    hi = max(support, key=lambda i: table[i].t)
    if t[lo] == t[hi]:
        return None
    rounded = [round(float(x) * 10**8) for x in w]
    weights = balance(table, rounded, lo, hi)
    try:
        return Cut.make(table, weights, speed, jump, energy)
    except ValueError:
        return None


def find(spec, sides=32, budget=512, endpoints=0):
    check("certificate" not in spec and type(budget) is int and 1 <= budget <= 16384)
    check(type(sides) is int and 2 <= sides <= 512)
    table, _, jump, _, models = scenario(spec)
    model = hardest(models)
    check("box" in model, "Для поиска нужна конечная область частот")
    box = tuple(map(Q, model["box"]))
    speed, energy = Q(model["total_speed"]), Q(model["energy"])
    tree = []
    cuts = []
    cache = {}
    attempts = 0

    def covers(cut, cell, depth):
        if cut.covers(cell, sides):
            return True
        if not endpoints or depth < 9:
            return False
        if cut not in cache:
            cache[cut] = refine(table, cut, speed, jump, energy, box, endpoints)
        deep = cache[cut]
        return deep and all(c.covers(cell, sides) for c in deep)

    def visit(cell, depth):
        nonlocal attempts
        a, b, c, d = cell
        for i in reversed(range(len(cuts))):
            if covers(cuts[i], cell, depth):
                tree.append(i)
                return
        check(
            len(tree) < 32766 and depth < 32 and attempts < budget,
            "Сертификат не найден в пределах бюджета поиска",
        )
        if depth >= 5 or (a == b and c == d):
            attempts += 1
            cut = propose(table, jump, energy, speed, (a + b) / 2, (c + d) / 2)
            if cut is not None and covers(cut, cell, depth):
                tree.append(len(cuts))
                cuts.append(cut)
                return
        axis = -1 if (b - a) ** 2 * c * 2 > (d - c) ** 2 * a else -2
        tree.append(axis)
        for child in split(cell, axis):
            visit(child, depth + 1)

    visit(box, 0)
    result = {
        "weights": [list(c.weights) for c in cuts],
        "tree": tree,
        "sides": sides,
        "refine": endpoints,
    }
    verify(table, jump, model, result)
    return result


def main():
    parser = argparse.ArgumentParser(description="Поиск контрастов для двух нормальных мод")
    parser.add_argument("model", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--sides", type=int, default=32)
    parser.add_argument("--budget", type=int, default=512)
    parser.add_argument("--endpoints", type=int, default=0, choices=range(7))
    args = parser.parse_args()
    if args.output.resolve() == args.model.resolve() or args.output.suffix != ".toml":
        parser.error("Укажите отдельный выходной файл .toml")
    try:
        data = tomllib.loads(args.model.read_text())
        proof = find(data, args.sides, args.budget, args.endpoints)
        src = "[certificate]\n" + "".join(f"{k} = {json.dumps(v)}\n" for k, v in proof.items())
        check(tomllib.loads(src) == {"certificate": proof})
        lab.write_file(args.output, src)
    except (ValueError, OSError, ImportError, ArithmeticError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
