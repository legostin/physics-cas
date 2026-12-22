"""Exact charge spaces for additional abelian currents of chiral multiplets."""

from itertools import combinations, product

import sympy as sp

from .bands import ZERO
from .expressions import Expressions, symbols
from .quadratic import squares
from .synthesis import vector
from .synthesis_lean import _linear, _real


def _table(data, limit):
    if not isinstance(data, dict) or len(data) > limit:
        raise ValueError("Проверьте размер таблицы зарядов")
    symbols(list(data))
    return sorted(data.items())


def equations(species):
    """Physical L/R conventions. Nonabelian irreps are singlet or fundamental.

    Y is in a common user-chosen unit. Overall Dynkin index factors are
    dropped only from equations required to vanish.
    """
    entries = _table(species, 24)
    if not entries:
        raise ValueError("Нужны фермионы")
    names = symbols([k for k, _ in entries])
    background = dict.fromkeys(("color", "weak_parity", "color_Y", "weak_Y", "gravity_Y", "Y3"), 0)
    matrix = {k: [] for k in ("color", "weak", "Y2X", "gravity", "YX2", "X3")}
    for _, f in entries:
        if not isinstance(f, dict) or set(f) - {"hand", "color", "weak", "y", "copies"}:
            raise ValueError("Проверьте описание фермиона")
        hand = f.get("hand")
        c, w, y, m = f.get("color", 1), f.get("weak", 1), f.get("y"), f.get("copies", 1)
        if (
            hand not in ("L", "R")
            or not all(type(v) is int for v in (c, w, y, m))
            or c not in (1, 3)
            or w not in (1, 2)
            or abs(y) > 1000
            or not 1 <= m <= 100
        ):
            raise ValueError("Нужны hand=L/R, color=1/3, weak=1/2, целые y и copies")
        sign = 1 if hand == "L" else -1
        color = sign * m * w * (c == 3)
        weak = sign * m * c * (w == 2)
        count = sign * m * c * w
        background["color"] += color
        background["weak_parity"] += abs(weak)
        background["color_Y"] += color * y
        background["weak_Y"] += weak * y
        background["gravity_Y"] += count * y
        background["Y3"] += count * y**3
        for row, value in zip(
            matrix.values(), (color, weak, count * y * y, count, count * y, count), strict=True
        ):
            row.append(value)
    background["weak_parity"] %= 2
    if any(background.values()):
        raise ValueError(f"Исходный спектр аномален {background}")
    powers = (1, 1, 1, 1, 2, 3)
    laws = {
        k: sum(a * x**p for a, x in zip(row, names, strict=True))
        for (k, row), p in zip(matrix.items(), powers, strict=True)
    }
    return names, laws


def linear(source, names):
    env = Expressions(names)
    expr = env.parse(source)
    row = [expr.diff(s) for s in names]
    if (
        env.nonzero
        or any(not x.is_Rational for x in row)
        or sp.expand(expr - sum(a * z for a, z in zip(row, names, strict=True)))
    ):
        raise ValueError("Заряды должны быть однородными линейными комбинациями")
    return row


def span(a):
    """Canonical, independent columns spanning the image."""
    rows, pivots = a.T.rref()
    return rows[: len(pivots), :].T


def kernel(a):
    cols = a.nullspace()
    return span(sp.Matrix.hstack(*cols)) if cols else sp.zeros(a.cols, 0)


def _simplify(factor, t):
    """Return a basis for a linear zero set, or None for a curved factor."""
    degree = sp.Poly(factor, *t).total_degree()
    if degree == 1:
        return kernel(sp.Matrix([[factor.diff(v) for v in t]]))
    if degree == 2:
        a = sp.hessian(factor, t) / 2
        if squares(a)[1] is None or squares(-a)[1] is None:
            return kernel(a)
    return None


def classify(names, laws, vertices, limit=128):
    """Factor remaining homogeneous constraints on successive nullspaces.

    All reductions preserve the real zero set. A nonlinear unresolved
    component stays in the report and never becomes a negative result.
    """
    rows = [*vertices]
    nonlinear = []
    for law in laws.values():
        if sp.Poly(law, *names).total_degree() <= 1:
            rows.append([law.diff(x) for x in names])
        else:
            nonlinear.append(law)
    initial = kernel(sp.Matrix(rows))
    pending = [initial]
    spaces = []
    trace = []
    unknown = []
    visited = set()
    while pending:
        basis = pending.pop()
        key = sp.ImmutableMatrix(basis)
        if key in visited:
            continue
        if len(visited) >= limit:
            unknown.append({"reason": "budget", "remaining": len(pending) + 1})
            break
        visited.add(key)
        t = sp.symbols(f"z0:{basis.cols}")
        mapping = dict(zip(names, basis * sp.Matrix(basis.cols, 1, t), strict=True))
        residual = [p.expand() for law in nonlinear if (p := law.xreplace(mapping)).expand() != 0]
        if not residual:
            spaces.append(basis)
            continue
        options = []
        for p in residual:
            factors = sp.factor_list(p, *t)[1]
            children = [_simplify(f, t) for f, _ in factors]
            options.append((sum(child is None for child in children), p, factors, children))
        _, p, factors, children = min(options, key=lambda s: s[0])
        trace.append(
            {
                "basis": directions(basis),
                "residual": str(p),
                "factors": [[str(f), int(m)] for f, m in factors],
            }
        )
        for (f, _), child in zip(factors, children, strict=True):
            if child is None:
                unknown.append(
                    {
                        "basis": directions(basis),
                        "factor": str(f),
                        "equations": list(map(str, residual)),
                    }
                )
            else:
                pending.append(span(basis * child))
    spaces = [
        a
        for a in spaces
        if not any(b.cols > a.cols and b.row_join(a).rank() == b.cols for b in spaces)
    ]
    return spaces, trace, unknown, sp.Matrix(rows)


def directions(basis):
    return [vector(list(col)) for col in basis.columnspace()]


def _operator(row, dressings, budget, basis):
    value = sp.Matrix([row]) * basis
    if value.is_zero_matrix:
        return {"insertions": {}, "degree": 0}
    if not dressings:
        return {"degree": None}
    cols = sp.Matrix(list(dressings.values())) * basis
    choices = sorted(
        (sum(map(abs, v)), v)
        for v in product(range(-budget, budget + 1), repeat=len(dressings))
        if 0 < sum(map(abs, v)) <= budget
    )
    for degree, v in choices:
        if (value + sp.Matrix([v]) * cols).is_zero_matrix:
            return {
                "insertions": {k: p for k, p in zip(dressings, v, strict=True) if p},
                "degree": degree,
            }
    return {"degree": None}


def _polynomial(expr, names, forms):
    terms = []
    for powers, a in sp.Poly(expr, *names).terms():
        if a:
            factors = [_real(a), *(f"({v})^{p}" for p, v in zip(powers, forms, strict=True) if p)]
            terms.append(" * ".join(factors))
    return " + ".join(terms) or "(0 : ℝ)"


def certify(proof, names, equations, basis, projection):
    forms = [_linear(row) for row in basis.tolist()]
    terms = [_polynomial(e, names, forms) + " = 0" for e in equations if e != 0]
    for row in projection.tolist():
        lhs = _polynomial(sp.Matrix(row).dot(sp.Matrix(names)), names, forms)
        terms.append(f"{lhs} = {_linear(sp.Matrix([row]) * basis)}")
    body = " ∧\n  ".join(terms)
    if basis.cols:
        args = " ".join(f"z{j}" for j in range(basis.cols))
        proof.claim(
            f"∀ {args} : ℝ, {body}",
            f"intro {args}\n  refine ⟨" + ", ".join("by ring" for _ in terms) + "⟩"
            if len(terms) > 1
            else f"intro {args}\n  ring",
        )
    else:
        proof.claim(body, "norm_num")


def _upper(proof, rows, projection):
    """Prove restrictions on composite charges using only linear equations."""
    upper = span(projection * kernel(rows))
    args = " ".join(f"z{i}" for i in range(rows.cols))
    for v in upper.T.nullspace():
        target = projection.T * v
        sol, t = rows.T.gauss_jordan_solve(target)
        weights = sol.xreplace(dict.fromkeys(t, ZERO))
        used = [(i, w) for i, w in enumerate(weights) if w]
        premises = "".join(f"{_linear(rows.row(i))} = 0 → " for i, _ in used)
        coeff = " + ".join(f"{_real(w)} * h{i}" for i, w in used)
        intro = "".join(f" h{i}" for i, _ in used)
        proof.claim(
            f"∀ {args} : ℝ, {premises}{_linear(target)} = 0",
            f"intro {args}{intro}\n  " + ("linear_combination " + coeff if used else "norm_num"),
        )
    return upper


def _sections(names, laws, constraints, species, spaces):
    # A rational section can saturate the projection even when the entire
    # cubic variety is not a union of linear spaces.
    attempts = []
    signature = {k: {"color": 1, "weak": 1, "copies": 1, **v} for k, v in species.items()}
    for i, j in combinations(range(len(names)), 2):
        a, b = str(names[i]), str(names[j])
        if signature[a] != signature[b]:
            continue
        row = [int(k == i) - int(k == j) for k in range(len(names))]
        found, _, _, _ = classify(names, laws, [*constraints, row], limit=24)
        attempts.append([a, b])
        for part in found:
            if part not in spaces:
                spaces.append(part)
        if len(attempts) == 12:
            break
    return attempts


def _chart(proof, names, laws, rows, spaces):
    """Solve a remaining homogeneous cubic along a singular line.

    A known direction p is usable if F(p*z + u) = A(u)*z + B(u)
    with A definite on a complement. The zero-denominator case is then
    exactly the whole line through p, including the origin.
    """
    initial = kernel(rows)
    n = initial.cols
    if not 2 <= n <= 6:
        return None
    variables = sp.symbols(f"z0:{n}")
    z, *tail = variables
    for direction in spaces:
        if direction.cols != 1:
            continue
        pivot = next(j for j, c in enumerate(direction) if c)
        transverse = initial - direction * initial[pivot, :] / direction[pivot]
        basis = direction.row_join(span(transverse))
        mapping = dict(zip(names, basis * sp.Matrix(variables), strict=True))
        residuals = [sp.expand(f.xreplace(mapping)) for f in laws.values()]
        remaining = [p for p in residuals if p != 0]
        if len(remaining) != 1 or sp.degree(remaining[0], z) != 1:
            continue
        f = remaining[0]
        a = f.diff(z)
        b = f.subs(z, 0)
        h = sp.hessian(a, tail) / 2
        if not h.det() or not (squares(h)[1] is None or squares(-h)[1] is None):
            continue
        forms = [_linear(row) for row in basis.tolist()]
        args = " ".join(map(str, variables))
        comp = _polynomial(laws["X3"], names, forms)
        den, const = (_polynomial(e, variables, variables) for e in (a, b))
        proof.claim(f"∀ {args} : ℝ, {comp} = ({den}) * z0 + ({const})", f"intro {args}\n  ring")
        return {
            "basis": directions(basis),
            "parameters": list(map(str, tail)),
            "line": "z0",
            "numerator": str(-b),
            "denominator": str(a),
            "exception": "all parameters zero, z0 free",
            "claim": proof.claims[-1],
        }
    return None


def derive(spec, channels, proof):
    names, laws = equations(spec.get("fermions"))
    vertices = spec.get("vertices", [])
    if not isinstance(vertices, list) or len(vertices) > 48:
        raise ValueError("Проверьте список vertices")
    constraints = [linear(v, names) for v in vertices]
    project = spec.get("vector")
    if not isinstance(project, dict) or not project or set(project) - set(channels):
        raise ValueError("Задайте составные заряды vector в выбранных каналах")
    projection = sp.Matrix([linear(project.get(c, "0"), names) for c in channels])
    operators = {k: linear(v, names) for k, v in _table(spec.get("operators", {}), 32)}
    dressings = {k: linear(v, names) for k, v in _table(spec.get("insertions", {}), 3)}
    budget = spec.get("degree", 3)
    if type(budget) is not int or not 0 <= budget <= 6:
        raise ValueError("Степень вставки должна быть от 0 до 6")
    spaces, trace, unknown, rows = classify(names, laws, constraints)
    upper = _upper(proof, rows, projection)
    attempts = _sections(names, laws, constraints, spec["fermions"], spaces) if unknown else []
    chart = _chart(proof, names, laws, rows, spaces) if unknown else None
    if not spaces:
        spaces = [sp.zeros(len(names), 0)]
    output = []
    images = []
    for basis in spaces:
        image = projection * basis
        visible = span(image)
        invisible = span(basis * kernel(image))
        if visible.cols:
            sol, params = image.gauss_jordan_solve(visible)
            lifts = basis * sol.xreplace(dict.fromkeys(params, ZERO))
        else:
            lifts = sp.zeros(len(names), 0)
        if projection * lifts != visible or lifts.row_join(invisible).rank() != basis.cols:
            raise ArithmeticError("Потеря направления при проекции заряда")
        basis = lifts.row_join(invisible)
        invariants = [
            *laws.values(),
            *(sp.Matrix([row]).dot(sp.Matrix(names)) for row in constraints),
        ]
        actions = {k: _operator(row, dressings, budget, basis) for k, row in operators.items()}
        for key, test in actions.items():
            if test["degree"] is not None:
                row = sp.Matrix(operators[key])
                for k, v in test["insertions"].items():
                    row += v * sp.Matrix(dressings[k])
                invariants.append(row.dot(sp.Matrix(names)))
        certify(proof, names, invariants, basis, projection)
        if visible not in images:
            images.append(visible)
        output.append(
            {
                "dimension": basis.cols,
                "image": images.index(visible),
                "lifts": directions(lifts),
                "invisible": directions(invisible),
                "operators": actions,
            }
        )
    return {
        "status": "PARAMETRIZED" if chart else "PARTIAL" if unknown else "COMPLETE",
        "chart": chart,
        "projection_status": "COMPLETE" if not unknown or upper in images else "PARTIAL",
        "linear_upper": directions(upper),
        "sections": attempts,
        "species": list(map(str, names)),
        "anomalies": {k: str(v) for k, v in laws.items()},
        "trace": trace,
        "unresolved": [] if chart else unknown,
        "branches": output,
    }, images
