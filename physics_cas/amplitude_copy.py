"""Exact inverse problem for two polynomial Compton factors, with optional 4D projections."""

from itertools import product
from math import prod

import sympy as sp

from .amplitude_search import F, K, S, T, U, check, num
from .expressions import Expressions

PAIRS = (S, U)
SU = S * U


def symmetric(p):
    return sp.expand(p - p.xreplace({S: U, U: S})) == 0


def divide(p, b):
    q, r = sp.div(p, b, S, U, domain=sp.QQ)
    return None if r else q


def read(spec):
    check(isinstance(spec, dict) and {"gravity"} <= set(spec) <= {"gravity", "masses2", "mixed"})
    gravity = spec["gravity"]
    check(isinstance(gravity, dict) and set(gravity) <= {"KK", "FK", "FF", "pole"})
    lang = Expressions(PAIRS)
    parts = [sp.expand(lang.parse(gravity.get(name, "0"))) for name in ("KK", "FK", "FF")]
    check(
        not lang.nonzero
        and all(
            p.is_polynomial(S, U) and symmetric(p) and sp.Poly(p, S, U).total_degree() <= 10
            for p in parts
        ),
        "Поправки должны быть симметричными полиномами",
    )
    pole = sp.Rational(num(gravity.get("pole", "0")))
    vals = spec.get("masses2", [])
    check(isinstance(vals, list) and len(vals) <= 16)
    masses = [sp.Rational(num(x)) for x in vals]
    check(len(set(masses)) == len(masses) and all(m >= 0 for m in masses))
    mixed = spec.get("mixed", True)
    check(type(mixed) is bool)
    a, b, d = parts
    return tuple(map(sp.expand, (1 - SU * T * a, -SU * T * b, -SU * (T * d + pole)))), masses, mixed


def divisors(poly, variables, record):
    scale, parts = sp.factor_list(poly, *variables)
    check(sp.expand(scale * prod(f**n for f, n in parts) - poly) == 0)
    record.append(
        {
            "polynomial": str(poly),
            "scale": str(scale),
            "factors": [[str(f), int(n)] for f, n in parts],
        }
    )
    check(prod(n + 1 for _, n in parts) <= 8192, "Слишком много делителей")
    for powers in product(*(range(n + 1) for _, n in parts)):
        left = prod((f**k for (f, _), k in zip(parts, powers, strict=True)), start=sp.S.One)
        right = scale * prod(f ** (n - k) for (f, n), k in zip(parts, powers, strict=True))
        yield sp.expand(left), sp.expand(right)


def normalized(poly, blk, record, *, tensor=False):
    # Constant normalization at the origin removes the scalar-unit ambiguity.
    variables = (K, F, S, U) if tensor else PAIRS
    choices = []
    for a, b in divisors(poly, variables, record):
        if tensor:
            if sp.Poly(a, K, F).total_degree() != 1 or sp.Poly(b, K, F).total_degree() != 1:
                continue
            if any(v.subs({K: 0, F: 0}) != 0 for v in (a, b)):
                continue
            x = a.coeff(K)
        else:
            x = a
        scale = x.subs({S: 0, U: 0})
        if not scale:
            continue
        pair = (sp.expand(a / scale), sp.expand(scale * b))
        if not all(map(symmetric, pair)):
            continue
        if tensor:
            if any(
                divide(v.coeff(K) - 1, blk) is None or divide(v.coeff(F), blk) is None for v in pair
            ):
                continue
        elif any(divide(v - 1, blk) is None for v in pair):
            continue
        choices.append(pair)
    return choices


def free_pair(z, blk, record):
    # At zero scalar mass the F^2 coefficient determines only the product of y's.
    d = divide(z, blk**2)
    if d is None:
        return []
    if d == 0:
        return [(sp.S.Zero, sp.S.Zero)]
    choices = []
    for a, b in divisors(d, PAIRS, record):
        if symmetric(a) and symmetric(b):
            choices.append((sp.expand(a * blk), sp.expand(b * blk)))
    scale = sp.Rational(record[-1]["scale"])
    root = sp.sqrt(scale)
    factors = sp.factor_list(d, S, U)[1]
    if root.is_Rational and all(n % 2 == 0 for _, n in factors):
        y = sp.expand(blk * root * prod(f ** (n // 2) for f, n in factors))
        if symmetric(y):
            choices.append((y, y))
    return choices


def lift(spec):
    (x, y, z), masses, mixed = read(spec)
    generic = len(masses) != 1
    blk = SU * T if mixed else SU
    record = []
    if generic:
        poly = sp.expand(x * K**2 + y * F * K + z * F**2)
        matches = normalized(poly, blk, record, tensor=True)
        solutions = [tuple((p.coeff(K), p.coeff(F)) for p in pair) for pair in matches]
    else:
        m = masses[0]
        xs = normalized(x, blk, record)
        if m:
            second = sp.expand(x - 2 * y / m + 4 * z / m**2)
            others = normalized(second, blk, record)
        else:
            others = free_pair(z, blk, record)
        check(len(xs) * len(others) <= 20000, "Слишком много разложений")
        solutions = [
            tuple(
                (a, sp.expand(m * (a - b) / 2) if m else b)
                for a, b in zip(pair, other, strict=True)
            )
            for pair, other in product(xs, others)
        ]
    base = {
        "scope": "tensor" if generic else "helicities",
        "target": [str(q) for q in (x, y, z)],
        "factorizations": record,
    }
    if not solutions:
        return base | {"status": "excluded"}
    left, right = min(
        solutions, key=lambda v: (v[0] != v[1], sum(len(str(x)) for p in v for x in p), str(v))
    )
    diff = [
        sp.expand(expr)
        for expr in (
            x - left[0] * right[0],
            y - left[0] * right[1] - left[1] * right[0],
            z - left[1] * right[1],
        )
    ]
    check(diff[0] == 0 and (not any(diff) if generic else 2 * diff[2] == masses[0] * diff[1]))
    factors = []
    for a, b in (left, right):
        g, f = divide(a - 1, SU), divide(b, SU)
        check(g is not None and f is not None and symmetric(g) and symmetric(f))
        check(not mixed or all(divide(v, T) is not None for v in (g, f)))
        factors.append({"g": str(g), "f": str(f)})
    return base | {
        "status": "square" if left == right else "pair",
        "witness": factors,
        "residual": [str(q) for q in diff],
    }


def from_basis(spec, terms, data):
    check(spec["spin"] == [2, 2] and spec.get("bose", True))
    check(
        isinstance(data, dict)
        and "weights" in data
        and set(data) <= {"weights", "masses2", "mixed"}
    )
    weights = data["weights"]
    check(isinstance(weights, dict) and weights.keys() <= terms.keys())
    pole = weights.get("pole0", "0")
    delta = sum(
        (sp.Rational(num(v)) * terms[k] for k, v in weights.items() if k != "pole0"), sp.S.Zero
    )
    d = sp.Poly(delta, K, F)
    gravity = {"pole": pole}
    for name, exp in zip(("KK", "FK", "FF"), ((2, 0), (1, 1), (0, 2)), strict=True):
        gravity[name] = str(d.coeff_monomial(exp))
    return {
        "gravity": gravity,
        "masses2": spec.get("masses2", ["0"]),
        **{k: v for k, v in data.items() if k != "weights"},
    }


def screen(spec):
    """Intersect both product hypotheses with the ENTIRE admissible measurement set.

    For two masses and contacts through weight six, the FF term of the
    normalized tensor must be divisible by (su)^2. This removes all three
    FF columns. Only FK remains possible for a pair and none for a square.
    """
    from .resilient_fit import cover, survey
    from .resilient_models import read as experiment

    check(set(spec) == {"measurements"} and isinstance(spec["measurements"], dict))
    raw = spec["measurements"]
    if "intensity" in raw:
        source = raw["intensity"]
        check(isinstance(source, dict))
        model = source.get("amplitude")
    else:
        model = raw.get("amplitude")
    check(isinstance(model, dict) and model.get("spin") == [2, 2])
    p = experiment(raw)
    check(
        model.get("bose", True)
        and len(model.get("masses2", [])) >= 2
        and model.get("contact_layers", 0) <= 2
        and bool(p.data),
        "Нужны показания, две массы и контактные члены не выше шестого порядка",
    )
    check(
        p.names == ("pole0", "local0_0", "local1_0", "local1_1")[: len(p.names)]
        and len(p.names) in (1, 2, 4)
    )
    all_fits = survey(p)
    out = {"columns": list(p.names), "full": all_fits}
    if not all_fits["minimal"]:
        return out | {"status": "conflict"}
    trials = []
    for label in ("square", "pair"):
        ids = (3,) if label == "pair" and len(p.names) == 4 and (3 in p.always or p.terms) else ()
        nodes = list(cover(p, (ids,)))
        trials.append({"hypothesis": label, "ids": list(ids), "nodes": nodes})
        allowed = next((node for node in nodes if "conflict" not in node["fit"]), None)
        if allowed is not None:
            strength = allowed["fit"]["point"][0] if ids else "0"
            return out | {
                "tests": trials,
                "status": label,
                "witness": {
                    "FK": strength,
                    "ignored": allowed["ignored"][0],
                    "photon_f": ["0", str(-sp.Rational(strength) * T)],
                },
            }
    return out | {"tests": trials, "status": "excluded"}
