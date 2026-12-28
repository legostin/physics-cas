"""Discover a cover excluding a joint clock law. Verification uses no SciPy."""

import argparse
import json
import tomllib
from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

from . import lab
from .mixing_cover import check
from .mixing_search import propose_weights
from .predict_cover import Cell, directions, setup, verify


class Uncovered(ValueError):
    """An optimizer starting point, with no implication of feasibility."""

    def __init__(self, cell, sides, attempts):
        l, h = cell.arc
        points = directions(sides)
        a, b, c, d = cell.box
        self.hint = {
            "box": list(map(str, cell.box)),
            "slow": str(2 / (a + b)),
            "fast": str(2 / (c + d)),
            "diagonal": [str(Q(x, r)) for x, _, r in (points[l], points[h])],
            "attempts": attempts,
        }
        super().__init__("Сертификат не найден, оставшаяся область требует отдельной проверки")


def propose(problem, u, v, points=None):
    p = problem
    w = propose_weights(
        p.source, p.jump, p.energy, p.speed, u, v, extra=p.target, rate=p.rate, directions=points
    )
    if w is None:
        return None
    w = [round(float(x) * 10**8) for x in w]
    n = len(p.source)
    j = max(range(n, len(w)), key=lambda i: abs(w[i]))
    w[j] -= sum(w[n:])
    try:
        return p.balanced(w)
    except ValueError:
        return None


def flexible(p, sides, budget, endpoints, timing, angles):
    """Frequency boxes, optionally split again by time windows or angle.

    An unsuccessful separation at a single frequency pair only decides
    where to subdivide. Acceptance always requires a complete tree.
    """
    tree = []
    known = {}
    catalogue = {}
    attempts = 0
    points = directions(sides)

    @lru_cache(maxsize=128)
    def refine(cut, rows):
        return replace(p, source=rows).refine(cut, endpoints)

    def covers(cut, cell, d):
        if cell.covers(cut, sides):
            return True
        if not endpoints or d < 9:
            return False
        parts = refine(cut, cell.problem.source)
        return parts and all(cell.covers(v, sides) for v in parts)

    def record(cut):
        idx = known.setdefault(cut.weights, len(known))
        tree.append(idx)

    def visit(cell, depth, t_used, a_used, hint=None):
        nonlocal attempts
        problem = cell.problem
        source = problem.source
        a, b, c, d = cell.box
        l, h = cell.arc
        cuts = catalogue.setdefault(source, {})
        if hint and hint not in cuts and covers(hint, cell, depth):
            cuts[hint] = None
            record(hint)
            return
        for old in reversed(cuts):
            if covers(old, cell, depth):
                record(old)
                return
        if len(tree) >= 65534 or depth >= 60 or attempts >= budget:
            raise Uncovered(cell, sides, attempts)
        axis = -1 if (b - a) ** 2 * c * 2 > (d - c) ** 2 * a else -2
        cut = None
        if depth >= 6:
            attempts += 1
            u, v = (a + b) / 2, (c + d) / 2
            cut = propose(problem, u, v, points[l : h + 1])
            if cut and covers(cut, cell, depth):
                cuts[cut] = None
                record(cut)
                return
            center = replace(cell, box=(u, u, v, v))
            # A dual valid exactly at the center may approach the boundary
            # from one side forever. Switch axes before chasing a zero margin.
            if depth >= 9 and (
                depth >= 16 + 2 * (t_used + a_used) or not cut or not covers(cut, center, depth)
            ):
                if t_used < len(timing):
                    axis = -4 - timing[t_used]
                    t_used += 1
                    cut = None
                elif a_used < angles and l + 1 < h:
                    axis = -3
                    a_used += 1
        tree.append(axis)
        for child in cell.divide(axis):
            visit(child, depth + 1, t_used, a_used, cut)

    visit(Cell(p, p.box, (0, sides + 1)), 0, 0, 0)
    return {"weights": list(map(list, known)), "tree": tree, "sides": sides, "refine": endpoints}


def find(spec, sides=32, budget=2048, endpoints=0, timing=(), angles=0):
    check("certificate" not in spec and "witness" not in spec)
    check(type(sides) is int and 2 <= sides <= 512 and type(budget) is int and 1 <= budget <= 32768)
    check(
        type(angles) is int and 0 <= angles <= 10 and type(endpoints) is int and 0 <= endpoints <= 6
    )
    p, _, _ = setup(spec)
    check("box" in p.model, "Для поиска нужна конечная область частот")
    check(isinstance(timing, (list, tuple)) and len(timing) <= 12)
    check(all(type(i) is int and 0 <= i < len(p.source) and p.source[i].width > 0 for i in timing))
    proof = flexible(p, sides, budget, endpoints, timing, angles)
    verify(p, proof)
    return proof


def compact(proof):
    return {k: proof[k] for k in ("sides", "refine", "tree")} | {
        "cuts": [" ".join(f"{j}:{c}" for j, c in enumerate(w) if c) for w in proof["weights"]]
    }


def encode(proof):
    if "weights" in proof:
        proof = compact(proof)
    text = "[certificate]\n" + "".join(
        f"{k} = {json.dumps(proof[k])}\n" for k in ("sides", "refine", "tree")
    )
    text += "cuts = [\n" + "".join(f"  {json.dumps(row)},\n" for row in proof["cuts"]) + "]\n"
    check(tomllib.loads(text) == {"certificate": proof})
    return text


def main():
    p = argparse.ArgumentParser(description="Поиск ограничений на другой прибор")
    p.add_argument("model", type=Path)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--hint", type=Path)
    p.add_argument("--sides", type=int, default=32)
    p.add_argument("--budget", type=int, default=2048)
    p.add_argument("--endpoints", type=int, default=0, choices=range(7))
    p.add_argument("--split", type=int, action="append", default=[])
    p.add_argument("--angles", type=int, default=0)
    args = p.parse_args()
    if args.output.suffix != ".toml" or args.model.resolve() == args.output.resolve():
        p.error("Укажите отдельный выходной файл .toml")
    if args.hint and (
        args.hint.suffix != ".json"
        or args.hint.resolve() in (args.model.resolve(), args.output.resolve())
    ):
        p.error("Для начальной точки нужен отдельный файл .json")
    try:
        spec = tomllib.loads(args.model.read_text())
        proof = find(spec, args.sides, args.budget, args.endpoints, args.split, args.angles)
        lab.write_file(args.output, encode(proof))
    except Uncovered as err:
        if args.hint:
            lab.write_file(args.hint, lab.encode(err.hint))
            print("UNRESOLVED", args.hint)
        raise SystemExit(str(err)) from None
    except (ArithmeticError, ImportError, OSError, ValueError) as err:
        p.error(str(err))


if __name__ == "__main__":
    main()
