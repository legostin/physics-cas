"""All-polarization tests in the weak-field limit along prescribed rays."""

import sympy as sp

from .atlas_scan import cuts, segments
from .atlas_scan import t as parameter
from .causality_symbol import System, blocks, check, curl, strings
from .hidden_probes import components
from .hidden_space import invariants, labels
from .uplift_system import vector

scale = sp.Symbol("s", real=True)


def hessian(space, weights, x):
    """Differentiate in invariant coordinates, then pull back both chain-rule terms."""
    n = len(x)
    variables = sp.symbols(f"v0:{n}")
    at = dict(zip(variables, x, strict=True))
    entries = sp.Matrix(invariants(space.m, variables))
    values = dict(zip(space.xs, entries.xreplace(at), strict=True))
    f = space.density(weights)
    gradient = sp.Matrix([f.diff(v) for v in space.xs])
    jac = entries.jacobian(variables).xreplace(at)
    H = jac.T * gradient.jacobian(space.xs).xreplace(values) * jac
    for c, g in zip(gradient.xreplace(values), entries, strict=True):
        if c:
            H += c * sp.hessian(g, variables).xreplace(at)
    return (sp.diag(*([1] * (n // 2) + [-1] * (n // 2))) + H).applyfunc(sp.expand)


def build(space, weights, point):
    return System(3, labels(space.m), hessian(space, weights, components(space, point)))


def signs(M):
    """Keep the first nonzero power, retaining later terms at exceptional couplings."""
    rows = []
    for j, c in enumerate((-M).charpoly().all_coeffs()[1:]):
        if not c:
            continue
        series = sp.Poly(c, scale)
        gcd = sp.Poly(0, parameter, domain=sp.QQ)
        row = []
        for (power,), coeff in reversed(series.terms()):
            p = sp.Poly(coeff, parameter, domain=sp.QQ)
            after = gcd.gcd(p.sqf_part()).monic()
            if after != gcd:
                row.append((power, p.as_expr()))
            gcd = after
            if gcd.degree() == 0:
                break
        rows.append((j + 1, row))
    return rows


def pencil(space, weights, raw):
    check(isinstance(raw, dict) and set(raw) == {"point", "normal"})
    x = components(space, raw["point"])
    n = vector(raw["normal"], 3)
    check(any(x) and sum(a * a for a in n) == 1)
    H = hessian(space, weights, tuple(scale * xj for xj in x))
    lift = sp.eye(len(x) // 2).col_join(blocks(curl(n), space.m))
    return (lift.T * H * lift).applyfunc(sp.expand)


def classify(rows, sign):
    for index, terms in rows:
        for k, c in terms:
            value = sign(c)
            if value < 0:
                return {"status": "outside", "coefficient": index, "power": k}
            if value > 0:
                break
    return {"status": "passes"}


def scan(space, weights, rays, limits):
    from .expressions import symbols

    check(isinstance(rays, dict) and 1 <= len(rays) <= 16)
    symbols(list(rays))
    systems = {k: signs(pencil(space, weights, rays[k])) for k in sorted(rays)}
    data = {
        "leading": {
            k: [
                {"coefficient": index, "terms": [[power, str(sp.factor(c))] for power, c in row]}
                for index, row in rows
            ]
            for k, rows in systems.items()
        }
    }

    def test(sign):
        for name, rows in systems.items():
            verdict = classify(rows, sign)
            if verdict["status"] != "passes":
                return {"ray": name, **verdict}
        return {"status": "passes"}

    if limits is None:
        return data | test(lambda c: int(sp.sign(c)))
    lo, hi = vector(limits, 2)
    check(lo < hi)
    coeff = list(dict.fromkeys(c for rows in systems.values() for _, row in rows for _, c in row))
    polys, poly = cuts(coeff)
    points = segments(poly, lo, hi)
    table = dict(zip(coeff, polys, strict=True))

    def at(a, b):
        def sign(c):
            p = table[c]
            if a != b and p.count_roots(a, b):
                return 0
            return int(sp.sign(p.eval(a)))

        return test(sign)

    data["cuts"] = str(sp.factor(poly.as_expr()))
    data["points"] = [{"at": strings([a, b]), **at(a, b)} for a, b in points]
    data["bands"] = []
    for i, (_, b) in enumerate(points[:-1]):
        q = (b + points[i + 1][0]) / 2
        data["bands"].append({"sample": str(q), **at(q, q)})
    options = [
        sp.Integer(j) for j in sorted(range(-8, 9), key=lambda j: (abs(j), -j)) if lo <= j <= hi
    ]
    options.extend(sp.Rational(b["sample"]) for b in data["bands"] if b["status"] == "passes")
    options.extend(a for a, b in points if a == b)
    data["status"] = (
        "feasible"
        if any(r["status"] == "passes" for r in data["points"] + data["bands"])
        else "excluded"
    )
    for q in options:
        if at(q, q)["status"] == "passes":
            data["sample"] = str(q)
            break
    return data
