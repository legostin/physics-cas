"""Reconstruct pole completions and test product bases against the raw Ward map."""

from fractions import Fraction as Q
from functools import lru_cache

import sympy as sp

from .amplitude_ward import VARIABLES, S, T, U, W, check, residues, solve, verify_basis
from .bridge_models import num
from .expressions import symbols

P, F, K = LETTERS = sp.symbols("P F K")


@lru_cache(maxsize=1)
def atoms():
    """Three elementary solutions. No input amplitude is assumed."""
    result = []
    for v in (residues(1, 0, 0), solve(1, 1, 2), residues(1, 1, 0)):
        nonzero = [e for e in v.polynomials() if e != 0]
        check(len(nonzero) == 1)
        result.append(nonzero[0])
    result[1] = sp.expand(-result[1] / result[1].coeff(S * W))
    return dict(zip(LETTERS, result, strict=True))


def product_basis(j, h, weight, bose):
    """Enumerate products of the inferred generators of the requested grade."""
    for i in range(h + 1):
        core = P ** (j - h) * F ** (h - i) * K**i
        left = weight - (3 * (j - h) + 2 * (h - i) + 4 * i)
        if left < 0 or left % 2:
            continue
        d = left // 2
        if bose:
            for k in range(d // 2 + 1):
                yield core * T ** (d - 2 * k) * (S * U) ** k
        else:
            for k in range(d + 1):
                yield core * S**k * U ** (d - k)


def product_origin(solution, j, h, r, ratio):
    """Try one product and a homogeneous scalar prefactor determined on the two axes."""
    for i in range(h + 1):
        core = P ** (j - h) * F ** (h - i) * K**i
        target = j + h + 2 + 2 * r
        power = (target - 3 * (j - h) - 2 * (h - i) - 4 * i) // 2
        if power < 0 or (power == 0 and ratio != 1):
            continue
        factor = sp.Integer(1) if not power else U**power + sp.Rational(ratio) * S**power
        raw = sp.Poly((core * factor).xreplace(atoms()), *VARIABLES).as_dict()
        scale = None
        for label, row, rhs in solution.rows:
            if label not in ("s", "u"):
                continue
            coeff = raw.get(solution.powers[next(iter(row))], 0)
            if coeff and scale is None:
                scale = rhs / Q(coeff)
            if (scale or 0) * coeff != rhs:
                break
        else:
            if scale:
                return sp.Rational(scale) * core * factor
    raise ValueError("Произведения не покрывают найденное решение")


def config(spec):
    check(
        isinstance(spec, dict)
        and "spin" in spec
        and set(spec)
        <= {"spin", "pole_cap", "ratio", "bose", "contact_layers", "masses2", "probes"}
    )
    spins = spec["spin"]
    check(isinstance(spins, list) and len(spins) == 2 and all(type(j) is int for j in spins))
    j, h = spins
    check(1 <= j <= 5 and 0 <= h <= j)
    cap = spec.get("pole_cap", 1)
    layers = spec.get("contact_layers", 0)
    check(type(cap) is int and 0 <= cap <= 4)
    check(type(layers) is int and 0 <= layers <= 4)
    bose = spec.get("bose", j == h)
    check(type(bose) is bool and (j == h or not bose))
    ratio = num(spec.get("ratio", "1"))
    raw = spec.get("masses2", ["0"])
    check(isinstance(raw, list) and 1 <= len(raw) <= 16)
    masses = list(map(num, raw))
    check(len(set(masses)) == len(masses) and all(m >= 0 for m in masses))
    return j, h, cap, ratio, bose, layers, masses


def search(spec):
    j, h, cap, ratio, bose, layers, masses = config(spec)
    trials = []
    for r in range(cap + 1):
        v = residues(j, h, r, ratio, bose)
        trials.append({"pole": r, **v.describe()})
        if not v.conflict:
            break
    else:
        return {"status": "excluded", "trials": trials}, None
    base = product_origin(v, j, h, r, ratio)
    powers = list(product_basis(j, h, j + h - 2 + 2 * r, bose))
    ambiguities = [S * U * c for c in powers]
    verify_basis(v, base.xreplace(atoms()), [a.xreplace(atoms()) for a in ambiguities])
    denom = S * U * T**r
    terms = {f"pole{i}": p / T**r for i, p in enumerate(powers)}
    table = []
    for layer in range(layers):
        weight = j + h + 2 * layer
        block = solve(j, h, weight, bose=bose)
        products = list(product_basis(j, h, weight, bose))
        verify_basis(block, sp.S.Zero, [x.xreplace(atoms()) for x in products])
        terms.update({f"local{layer}_{i}": x for i, x in enumerate(products)})
        table.append({"weight": weight, **block.describe()})

    # On four-dimensional four-point kinematics F*(2K + mass2*F) vanishes.
    # Keep independent columns of the two helicity restrictions, in order.
    relations, reduced = project(terms, r, masses)
    reduced_names = list(reduced)
    projected = [str(x) for x in masses]
    out = {
        "status": "found",
        "trials": trials,
        "pole": r,
        "bose": bose,
        "generators": {str(k): str(x) for k, x in atoms().items()},
        "numerator": str(base),
        "denominator": str(denom),
        "contacts": table,
        "basis": {name: str(x) for name, x in terms.items()},
        "four_dimensional": {
            "masses2": projected,
            "independent": reduced_names,
            "relations": relations,
        },
    }
    out["four_dimensional"]["shadows"] = {
        key: {key: "1", **{name: str(-Q(x)) for name, x in row.items()}}
        for key, row in relations.items()
    }
    if "probes" in spec:
        out["probes"] = evaluate(base / denom, reduced, masses, spec["probes"])
    return out, terms


def project(terms, r, masses):
    reduced = {}
    pivots = {}
    dependent = {}
    for name, x in terms.items():
        poly = sp.Poly(sp.cancel(x * T**r), S, U, P, F, K, domain=sp.QQ)
        column = {}
        for idx, mass in enumerate(masses):
            for (s, u, p, f, k), value in poly.terms():
                if f:
                    value *= (-sp.Rational(mass) / 2) ** k
                    f, k = f + k, 0
                key = idx, s, u, p, f, k
                column[key] = column.get(key, 0) + value
        column = {z: a for z, a in column.items() if a}
        original = {name: sp.S.One}
        while column:
            head = min(column)
            if head not in pivots:
                y = column[head]
                pivots[head] = (
                    {z: a / y for z, a in column.items()},
                    {z: a / y for z, a in original.items()},
                )
                reduced[name] = x
                break
            scale = column[head]
            for d, row in zip((column, original), pivots[head], strict=True):
                for z, a in row.items():
                    b = d.get(z, 0) - scale * a
                    if b:
                        d[z] = b
                    else:
                        d.pop(z, None)
        else:
            dependent[name] = {z: str(-a) for z, a in original.items() if z != name}
    return dependent, reduced


def evaluate(amp, terms, masses, probes):
    """Centre-of-mass momenta, equal scalar masses, complex null transverse vectors."""
    check(isinstance(probes, dict) and 1 <= len(probes) <= 40)
    symbols(list(probes))
    rows = {}
    for name, raw in sorted(probes.items()):
        check(isinstance(raw, list) and len(raw) in (3, 4))
        idx = raw[3] if len(raw) == 4 else 0
        check(type(idx) is int and 0 <= idx < len(masses))
        mass = masses[idx]
        q, z = map(num, raw[:2])
        sign = raw[2]
        check(type(sign) is int and sign in (-1, 1) and q > 0 and q * q > mass and z > 0)
        s = (q * q - mass) / 2
        energy = s / q
        cos = (1 - z * z) / (1 + z * z)
        sin = 2 * z / (1 + z * z)
        t = -(energy**2) * (1 - cos)
        u = -s - t
        check(s > 0 and u < 0 and t < 0)
        point = dict(
            zip(
                VARIABLES,
                map(sp.Rational, [s, u, 0, energy * sin, -energy * sin, energy * sin, sign - cos]),
                strict=True,
            )
        )
        values = {k: v.xreplace(point) for k, v in atoms().items()} | {
            S: sp.Rational(s),
            U: sp.Rational(u),
        }
        check(values[F] * (2 * values[K] + mass * values[F]) == 0)
        rows[name] = {
            "mass2": str(mass),
            "s": str(s),
            "u": str(u),
            "t": str(t),
            "base": str(amp.xreplace(values)),
            "row": [str(c.xreplace(values)) for c in terms.values()],
        }
    return rows
