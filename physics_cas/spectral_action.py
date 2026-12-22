"""Linearize a Higgs sector, then synthesize and audit exact force cancellation."""

from dataclasses import dataclass

import sympy as sp

from .expressions import Expressions, symbols
from .quadratic import squares
from .synthesis import vector
from .synthesis_lean import _real
from .validated import Interval
from .yukawa import exponential, point, render


def rows(matrix):
    return list(map(vector, matrix.tolist()))


@dataclass(frozen=True)
class Vacuum:
    variables: tuple
    gradient: sp.Matrix
    kinetic: sp.Matrix
    hessian: sp.Matrix
    charges: sp.Matrix
    vev: sp.Rational


def linearize(spec, channels):
    if not isinstance(spec, dict) or set(spec) - {
        "fields",
        "vacuum",
        "coupling",
        "potential",
        "mass",
        "kinetic",
        "solve",
        "design",
    }:
        raise ValueError("Проверьте поля spectra")
    fields = symbols(spec.get("fields"))
    parameters = symbols(spec.get("solve", []))
    features = symbols(channels)
    n = len(fields)
    if not 1 <= n <= 4 or len(parameters) > 5:
        raise ValueError("Допустимы до четырёх полей и пяти неизвестных")
    nums = Expressions(())
    values = nums.vector(spec.get("vacuum"), n)
    if values[0] <= 0:
        raise ValueError("Радиус вакуума должен быть положителен")
    vacuum = dict(zip(fields, values, strict=True))
    K = sp.eye(n)
    if "kinetic" in spec:
        raw = spec["kinetic"]
        if not isinstance(raw, list) or len(raw) != n:
            raise ValueError("Проверьте размер кинетической матрицы")
        K = sp.Matrix([nums.vector(row, n) for row in raw])
    if K != K.T or K[:, 0] != sp.eye(n)[:, 0] or not K.det() or squares(K)[1] is not None:
        raise ValueError("Нужна положительная кинетика и каноническая радиальная координата")
    potential_env = Expressions((*fields, *parameters))
    mass_env = Expressions((*fields, *parameters, *features))
    potential = potential_env.parse(spec.get("potential"))
    mass = mass_env.parse(spec.get("mass"))
    h = fields[0]
    if (
        potential_env.nonzero
        or mass_env.nonzero
        or any(sp.expand(e.xreplace({h: -h}) - e) for e in (potential, mass))
    ):
        raise ValueError("Потенциал и масса должны быть полиномами по квадрату радиального поля")
    if sp.expand(mass.xreplace(vacuum) - 1):
        raise ValueError("Нормируйте массу на единицу в вакууме")

    def gradient(f):
        return sp.Matrix([sp.expand(f.diff(x).xreplace(vacuum)) for x in fields])

    grad = gradient(potential)
    H = sp.hessian(potential, fields).xreplace(vacuum).applyfunc(sp.expand)
    slopes = gradient(mass)
    B = slopes.jacobian(features)
    if any(sp.expand(e) for e in slopes - B * sp.Matrix(features)) or any(
        e.free_symbols - set(parameters) for e in B
    ):
        raise ValueError("Производная массы должна быть линейна по свойствам вещества")
    if parameters and any(sp.Poly(e, *parameters).total_degree() > 1 for e in [*grad, *H, *B]):
        raise ValueError("Нужна аффинная зависимость производных от искомых коэффициентов")
    return Vacuum(parameters, grad, K, H, B, values[0])


def constraints(vac, q, M):
    """BᵀK⁻¹B = qqᵀ and HK⁻¹B = M²B in the positive kinetic metric."""
    B = vac.charges
    D = vac.kinetic.inv() * B
    pivot = next(i for i, a in enumerate(q) if a)
    # Consequence of Gram equality. Helps elimination without losing signs.
    aligned = B * q[pivot] - B[:, pivot] * q.T
    norm = (B.T * D - q * q.T)[pivot, pivot]
    raw = [*vac.gradient, *aligned, norm, *(vac.hessian * D - M**2 * B)]
    return list(dict.fromkeys(p for e in raw if (p := sp.expand(e)) != 0))


def candidates(equations, variables):
    """Exact rational leaves. Never discard a real algebraic or free branch silently."""
    leaves = []
    open_sets = []
    remaining = 96

    def visit(system, unknown, known):
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            open_sets.append({"reason": "budget"})
            return
        if not unknown:
            if not any(system):
                leaves.append(known)
            return
        basis = sp.groebner(system, *unknown, order="lex", domain=sp.QQ)
        if basis.contains(sp.S.One):
            return
        one = next((p for p in reversed(list(basis)) if len(p.free_symbols) == 1), None)
        fixed = {str(k): str(v) for k, v in known.items()}
        if one is None:
            open_sets.append({"fixed": fixed, "remaining": vector(basis), "reason": "free"})
            return
        var = next(iter(one.free_symbols))
        for factor, _ in sp.factor_list(one, var)[1]:
            f = sp.Poly(factor, var)
            if f.degree() == 1:
                val = -f.nth(0) / f.nth(1)
                visit(
                    [p.subs(var, val) for p in basis],
                    tuple(u for u in unknown if u != var),
                    {**known, var: val},
                )
            elif f.count_roots(-sp.oo, sp.oo):
                open_sets.append(
                    {
                        "fixed": fixed,
                        "remaining": vector(basis),
                        "factor": str(factor),
                        "reason": "algebraic",
                    }
                )

    visit(equations, variables, {})
    return leaves, open_sets


def _polynomial(p, z):
    return " + ".join(f"{_real(c)} * z^{i}" for (i,), c in sp.Poly(p, z).terms())


def _witness(proof, K, H, B, q, M, match):
    # At equality the proposed field solution works for every Fourier mode.
    # Otherwise provide a positive momentum at which two channel responses differ.
    z = sp.Symbol("z")
    A = z * K + H
    if match:
        D = K.inv() * B
        tests = [f"{_real(x)} = {_real(y)}" for x, y in zip(B.T * D, q * q.T, strict=True)]
        for i in range(K.rows):
            for j in range(B.cols):
                lhs = " + ".join(
                    f"({_polynomial(A[i, k], z)}) * {_real(D[k, j])}" for k in range(K.cols)
                )
                tests.append(f"{lhs} = (z + {_real(M**2)}) * {_real(B[i, j])}")
        goal = " ∧\n  ".join(tests)
        proof.claim(
            "∀ z : ℝ, " + goal, "intro z\n  refine ⟨" + ", ".join("by ring" for _ in tests) + "⟩"
        )
        return {"claim": proof.claims[-1], "field_numerator": rows(D)}
    # Cleared numerators have degree at most dim(K).
    for node in range(1, K.rows + 2):
        matrix = node * K + H
        d = matrix.inv() * B
        diff = B.T * d - q * q.T / (node + M**2)
        if any(diff):
            i, j = next((i, j) for i in range(B.cols) for j in range(i, B.cols) if diff[i, j])

            def dot(row, col=d[:, j]):
                return " + ".join(f"{_real(x)} * {_real(y)}" for x, y in zip(row, col, strict=True))

            tests = [f"{dot(matrix[r, :])} = {_real(B[r, j])}" for r in range(K.rows)]
            tests.append(f"({dot(B[:, i])}) * {_real(node + M**2)} ≠ {_real(q[i])} * {_real(q[j])}")
            proof.claim(" ∧\n  ".join(tests), "norm_num")
            return {
                "claim": proof.claims[-1],
                "momentum_squared": node,
                "channels": [i, j],
                "difference": str(diff[i, j]),
            }
    raise ArithmeticError("Не найдено различие статических откликов")


def _modes(K, H, B):
    """Projectors of K⁻¹H, with coincident eigenvalues handled as one pole."""
    T = K.inv() * H
    z = sp.Symbol("z")
    f = T.charpoly(z).as_poly()
    P = f.sqf_part()
    # Adjugate of zI−T with repeated factors removed.
    adj = (z * sp.eye(K.rows) - T).adjugate()
    reduced = adj.applyfunc(lambda p: sp.cancel(p * P.as_expr() / f.as_expr()))
    numerator = B.T * reduced * K.inv() * B
    result = []
    enclosures = f.intervals(eps=sp.Rational(1, 10**45))
    for (root, mult), ((lo, hi), count) in zip(
        f.real_roots(multiple=False), enclosures, strict=True
    ):
        if mult != count or hi < 0:
            raise ArithmeticError("Несогласованные границы корней")
        # Reduce each residue in the algebraic field before substituting.
        # A zero residue is then detected even for non-radical roots.
        minimal = sp.Poly(sp.minpoly(root, z), z, domain=sp.QQ)
        inv = P.diff().set_domain(sp.QQ).invert(minimal)
        residue_poly = numerator.applyfunc(
            lambda p, inv=inv, minimal=minimal: (
                (sp.Poly(p, z, domain=sp.QQ) * inv).rem(minimal).as_expr()
            )
        )
        hidden = residue_poly.is_zero_matrix
        residue = residue_poly.subs(z, root)
        result.append(
            (
                root,
                residue_poly,
                {
                    "mass_squared": str(root),
                    "multiplicity": int(mult),
                    "mass": str(sp.sqrt(root)),
                    "invisible": hidden,
                    "residue": rows(residue),
                    "isolate": vector([max(lo, sp.S.Zero), hi]),
                },
            )
        )
    if sum(r["multiplicity"] for _, _, r in result) != K.rows:
        raise ArithmeticError("Не удалось восстановить спектр")
    return result


def _force_interval(mass, t):
    # (1+x)exp(-x) decreases on x≥0. Bound the entire tail beyond x=128.
    lo, hi = mass.rational()

    def force(x):
        return point(1 + x) * exponential(-x)

    return Interval(force(hi * t).lo if hi * t <= 128 else 0, force(min(lo * t, 128)).hi)


def _signals(modes, M, q, bodies, radii, match):
    result = {}
    for name, features in bodies.items():
        x = sp.Matrix(list(map(sp.Rational, features)))
        v = (q.dot(x)) ** 2
        terms = []
        intervals = []
        z = sp.Symbol("z")
        for root, residue, record in modes:
            if record["invisible"]:
                continue
            w = sp.Poly((x.T * residue * x)[0], z, domain=sp.QQ)
            if not w.is_zero:
                terms.append((sp.sqrt(root), w.eval(root)))
                lo, hi = map(sp.Rational, record["isolate"])
                sq = Interval(point(lo).lo, point(hi).hi)
                mass = Interval(
                    Interval.root(lo, 2).lo if lo else 0, Interval.root(hi, 2).hi if hi else 0
                )
                weight = point(0)
                for c in w.all_coeffs():
                    weight = weight * sq + point(c)
                if weight.hi < 0:
                    raise ArithmeticError("Отрицательный вклад в паре одинаковых тел")
                intervals.append((mass, Interval(max(0, weight.lo), weight.hi)))

        def signal(t, intervals=intervals, v=v):
            if match:
                return ["0", "0"]
            out = point(-v) * _force_interval(point(M), t)
            for m, strength in intervals:
                out += strength * _force_interval(m, t)
            return render(out)

        result[name] = {
            "scalar": [[str(m), str(w)] for m, w in terms],
            "vector": str(v),
            "excess": {str(r): signal(r) for r in radii},
        }
    return result


def analyze(vac, q, M, bodies, radii, proof):
    eqs = constraints(vac, q, M)
    leaves, unknown = candidates(eqs, vac.variables) if vac.variables else ([{}], [])
    solutions = []
    rejected = []
    K = vac.kinetic
    for sol in leaves:
        H = vac.hessian.xreplace(sol)
        B = vac.charges.xreplace(sol)
        values = {str(k): str(sol[k]) for k in vac.variables}
        if any(vac.gradient.xreplace(sol)) or squares(H)[1] is not None:
            if not vac.variables:
                raise ValueError("Нужна стационарная точка без отрицательных квадратов масс")
            rejected.append(values)
            continue
        D = K.inv() * B
        match = B.T * D == q * q.T and H * D == M**2 * B
        if vac.variables and not match:
            raise ArithmeticError("Не подтверждена найденная компенсация")
        modes = _modes(K, H, B)
        item = {
            "parameters": values,
            "hessian": rows(H),
            "charges": rows(B),
            "matched": match,
            "spectrum": [r for _, _, r in modes],
            "witness": _witness(proof, K, H, B, q, M, match),
        }
        if bodies:
            item["self_pairs"] = _signals(modes, M, q, bodies, radii, match)
        solutions.append(item)
    return {
        "parameters": vector(vac.variables),
        "kinetic": rows(K),
        "gradient": vector(vac.gradient),
        "hessian": rows(vac.hessian),
        "charges": rows(vac.charges),
        "conditions": vector(eqs),
        "status": ("FIXED" if not vac.variables else "PARTIAL" if unknown else "COMPLETE"),
        "unresolved": unknown,
        "unstable": rejected,
        "solutions": solutions,
    }
