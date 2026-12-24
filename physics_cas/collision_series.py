"""Formal characteristic initial value problem for counterpropagating pulses."""

from math import factorial

import sympy as sp
from sympy.polys.rings import ring

from .causality_symbol import strings
from .hidden_space import invariants
from .uplift_system import dot, vector

R, u, v = ring("u,v", sp.QQ)


def check(ok, message="Проверьте данные встречных волн"):
    if not ok:
        raise ValueError(message)


def moment(j):
    n = 5 * j
    return sp.Rational(4**n * factorial(n) ** 2, factorial(2 * n + 1))


def factor(power, right):
    r = 1 + power // 2
    return (r - 1) * moment(r) ** 2 / (2 * dot(right, right) * moment(2))


def fields(d, h, a, b):
    """Physical components in hidden_space order, with h the axial magnetic field."""
    E, B = [], []
    for i, (e, mag) in enumerate(zip(d, h, strict=True)):
        j = 2 * i
        E.extend((e, a[j] + b[j], a[j + 1] + b[j + 1]))
        B.extend((a[j] - b[j], a[j + 1] - b[j + 1], mag))
    return tuple(E + B)


def unpack(point):
    n = len(point) // 2
    d, h = point[:n:3], point[n + 2 :: 3]
    a, b = [], []
    for i in range(0, n, 3):
        for j in (0, 1):
            x, y = point[i + j + 1], point[n + i + j]
            a.append((x + y) / 2)
            b.append((x - y) / 2)
    check(fields(d, h, a, b) == tuple(point))
    return {"electric": strings(d), "magnetic": strings(h), "right": strings(a), "left": strings(b)}


def read(raw, m):
    check(isinstance(raw, dict) and set(raw) == {"electric", "magnetic", "right", "left", "power"})
    k = raw["power"]
    check(type(k) is int and k in (2, 4, 6, 8))
    d, h = (vector(raw[key], m) for key in ("electric", "magnetic"))
    a, b = (vector(raw[key], 2 * m) for key in ("right", "left"))
    check(any(a) and any(b), "Нужны две ненулевые волны")
    return k, d, h, a, b


def primitive(poly, axis):
    result = {}
    for (i, j), c in poly.items():
        key = (i, j + 1) if axis else (i + 1, j)
        result[key] = c / key[axis]
    return R.from_dict(result)


def mul(x, y, limit):
    """Truncated series in incoming amplitude, coefficients in Q[u,v]."""
    out = {}
    for i, a in x.items():
        for j, b in y.items():
            if i + j <= limit and a and b:
                k = i + j
                out[k] = out.get(k, 0) + a * b
    return out


def evaluate(table, x, limit):
    cache = {}

    def product(key):
        if not key:
            return {0: R.one}
        if len(key) == 1:
            return x[key[0]]
        if key not in cache:
            cache[key] = mul(product(key[:-1]), x[key[-1]], limit)
        return cache[key]

    for terms in table:
        result = {}
        for key, c in terms:
            for k, value in product(key).items():
                result[k] = result.get(k, R.zero) + value * c
        yield {k: value for k, value in result.items() if value}


def compile_polys(expressions, xs):
    return [
        [
            (tuple(i for i, n in enumerate(key) for _ in range(n)), sp.QQ.convert(c))
            for key, c in sp.Poly(expr, *xs, domain=sp.QQ).terms()
            if c
        ]
        for expr in expressions
    ]


def gradient(space, weights, h):
    """Differentiate before eliminating longitudinal electric components."""
    m = space.m
    y = sp.symbols(f"w0:{5 * m}")
    z = invariants(m, fields(y[:m], h, y[m : 3 * m], y[3 * m :]))
    transform = compile_polys(z, y)
    law = space.density(weights)
    derivatives = compile_polys([law.diff(x) for x in space.xs], space.xs)
    slots = [
        (i, j) for i, p in enumerate(z) for j, t in enumerate(y) if p.has(t) and derivatives[i]
    ]
    jac = compile_polys([z[i].diff(y[j]) for i, j in slots], y)

    def at(x, limit):
        values = list(evaluate(transform, x, limit))
        grad = list(evaluate(derivatives, values, limit))
        out = [R.zero for _ in x]
        for (i, j), elem in zip(slots, evaluate(jac, x, limit), strict=True):
            for k, a in elem.items():
                if b := grad[i].get(limit - k):
                    out[j] += a * b
        return out

    return at


def outgoing(wave, axis, power):
    """Evaluate at the far boundary and integrate the flux and its first moment."""
    energy, shift = {}, {}
    for series in wave:
        edge = {k: p.evaluate(1 - axis, 1) for k, p in series.items() if p}
        for k, square in mul(edge, edge, power + 2).items():
            for (i,), c in square.items():
                energy[k] = energy.get(k, 0) + c / (i + 1)
                shift[k] = shift.get(k, 0) + c / (i + 2)
    check(all(not e for k, e in energy.items() if k > 2), "Нарушен баланс энергии импульса")
    return {
        "fluence": str(sp.Rational(energy[2])),
        "delay": {
            str(k): str(sp.Rational(shift.get(k + 2, 0) / energy[2]))
            for k in range(2, power + 1, 2)
        },
    }


def propagate(space, weights, pulse):
    """Direct series solution. No probe row or inverse calibration is used."""
    m = space.m
    power, d, h, A, B = read(pulse, m)
    grad = gradient(space, weights, h)
    e = [{0: R.one * t} for t in d]
    a = [{1: (4 * u * (1 - u)) ** 5 * t} for t in A]
    b = [{1: (4 * v * (1 - v)) ** 5 * t} for t in B]
    for j in range(3, power + 2, 2):
        # P starts at transverse order four, hence P_a[j] needs e only to j-3.
        if j >= 7:
            for s, change in zip(e, grad(e + a + b, j - 3)[:m], strict=True):
                s[j - 3] = -change
        g = grad(e + a + b, j)[m:]
        for i in range(2 * m):
            source = -(g[i].diff(0) + g[i + 2 * m].diff(1)) / 4
            a[i][j] = primitive(source, 1)
            b[i][j] = primitive(source, 0)
    return {"right": outgoing(a, 0, power), "left": outgoing(b, 1, power)}
