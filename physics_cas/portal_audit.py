"""Check a projective proof tree without an optimizer or executing Lean source."""

import json
from fractions import Fraction as F
from math import isqrt

from .contrast import dot
from .portal_search import fixed_constraints, master, roots, split


def check(ok):
    if not ok:
        raise ValueError("Неверный сертификат совместной модели")


def _prices(problem, vertices, result):
    names, cols, rhs = master(problem, vertices, False)

    def price(weights, sign):
        check(set(weights) <= set(map(str, range(len(rhs)))))
        y = [F(weights.get(str(i), 0)) for i in range(len(rhs))]
        check(min(y) >= 0)
        for name, col in zip(names, cols, strict=True):
            check(dot(y, col) >= sign * int(name == "vector"))
        return dot(y, rhs)

    if result["status"] == "EXCLUDED":
        check(price(result["dual"], 0) < 0)
        return None
    if result["status"] == "UNRESOLVED":
        return (F(0), None)
    check(result["status"] == "BOUNDED")
    bounds = []
    for key, sign in (("lower", -1), ("upper", 1)):
        node = result[key]
        bound = F(node["value"])
        check(price(node["dual"], sign) == sign * bound)
        bounds.append(bound)
    check(0 <= bounds[0] <= bounds[1])
    return tuple(bounds)


def _variables(names, cols, rhs, weights):
    check(set(weights) <= set(names))
    x = [F(weights.get(k, 0)) for k in names]
    check(
        min(x) >= 0
        and all(
            z > 0 for k, z in zip(names, x, strict=True) if k == "inverse" or k.startswith("gain")
        )
    )
    for row, b in zip(zip(*cols, strict=True), rhs, strict=True):
        check(dot(row, x) <= b)
    return F(weights.get("vector", 0))


def _integer(problem, covered, result, limit):
    if result["status"] == "INCOMPLETE":
        return
    height = limit + 1
    if result["status"] == "MINIMUM":
        a, b, w = result["coefficients"]
        check(all(type(v) is int for v in (a, b, w)) and a >= 0 and w >= 0)
        height = a + abs(b)
        check(0 < height <= limit and result["height"] == height)
        args = master(problem, [(F(a), F(b))], True)
        check(_variables(*args, result["witness"]) == F(w * w, a * a + b * b))
        rhs = fixed_constraints(problem, (a, b, w))
        _variables(list(problem.nuisance), list(problem.nuisance.values()), rhs, result["fit"])
    else:
        check(result["status"] == "EXCLUDED")
    extra = {}
    for test in result["checked"]:
        a, b = test["pair"]
        extra[a, b] = _prices(problem, [(F(a), F(b))], test["outer"])
    for h in range(1, height):
        for vertices, bounds in covered:
            (x, y), (r, s) = vertices
            left, right = sorted((x * h, r * h))
            for a in range(int(left), int(right) + 1):
                if a < left:
                    continue
                b = (h - a) * (1 if y + s > 0 else -1)
                entry = extra.get((a, b), bounds)
                if entry is not None:
                    lo, hi = entry
                    check(hi is not None)
                    den = a * a + b * b
                    w = isqrt(int(hi * den))
                    check(w * w < lo * den)


def branch(problem, result, tol, limit):
    leaves = result["leaves"]
    pending = list(enumerate(roots(problem.dimension)))
    pending = [(str(i), v) for i, v in pending]
    nodes = {}
    covered = []
    count = 0
    while pending:
        path, vertices = pending.pop()
        if path not in leaves:
            count += 1
            check(count < len(leaves) and problem.dimension > 1)
            pending.extend((path + "." + str(i), v) for i, v in enumerate(split(vertices)))
            continue
        nodes[path] = vertices
        bounds = _prices(problem, vertices, leaves[path])
        if bounds is not None:
            covered.append((vertices, bounds))
    check(count == result["splits"] and nodes.keys() == leaves.keys())
    if not covered:
        check(
            result["status"] == "EXCLUDED"
            and not result["slices"]
            and not {"integer", "bridges", "outer", "inner"}.intersection(result)
        )
        return
    if limit:
        _integer(problem, covered, result["integer"], limit)
    else:
        check("integer" not in result)
    if all(b is not None for _, (_, b) in covered):
        low = min(a for _, (a, b) in covered)
        high = max(b for _, (a, b) in covered)
        check(result["outer"] == [str(low), str(high)])
    else:
        check("outer" not in result)
    intervals = {}
    for item in result["slices"]:
        x = tuple(map(F, item["ray"]))
        check(len(x) == problem.dimension and x not in intervals)
        args = master(problem, [x], True)
        limits = []
        for end in ("lower", "upper"):
            z = item[end]
            w = _variables(*args, z["witness"])
            check(w == F(z["value"]))
            limits.append(w)
        check(limits[0] <= limits[1])
        intervals[x] = limits
    cover = list(intervals.values())
    for path, weights in result.get("bridges", {}).items():
        x, y = nodes[path]
        check(dot(x, y) > 0)
        _variables(*master(problem, (x, y), True, bridge=True), weights)
        cover.append((min(intervals[x][0], intervals[y][0]), max(intervals[x][1], intervals[y][1])))
    if not cover:
        check("inner" not in result and result["status"] == "UNRESOLVED")
        return
    union = []
    for a, b in sorted(map(tuple, cover)):
        if union and a <= union[-1][1]:
            union[-1][1] = max(union[-1][1], b)
        else:
            union.append([a, b])
    check(result["inner"] == [[str(a), str(b)] for a, b in union])
    if "outer" in result:
        check(low <= union[0][0] <= union[-1][1] <= high)
    precise = "outer" in result and union[0][0] - low <= tol and high - union[-1][1] <= tol
    check(result["status"] == ("BRACKETED" if precise else "WITNESS"))


def audit(path):
    from .portals import compile_model, prediction
    from .portals_lean import proof

    report = json.loads(path.read_text())
    try:
        data = report["input"]
        expected, tasks, tol, steps = compile_model(data)
        cases = report["portals"]["branches"]
        check(cases.keys() == tasks.keys())
        for key, p in tasks.items():
            record = cases[key]
            check(
                record["splits"] <= steps
                and len(record["leaves"]) <= steps + 2 ** (p.dimension - 1)
            )
            branch(p, record, tol, data["portals"].get("integer_limit", 0))
            if record.get("integer", {}).get("status") == "MINIMUM":
                check(record["prediction"] == prediction(expected, p, key, record["integer"]))
            else:
                check("prediction" not in record)
            expected["portals"]["branches"][key] = {k: v for k, v in record.items() if k != "lean"}
        proof(expected, tasks)
        check(expected == report)
    except (KeyError, IndexError, TypeError, AttributeError, ZeroDivisionError) as exc:
        raise ValueError("Повреждён отчёт portals") from exc
    return report
