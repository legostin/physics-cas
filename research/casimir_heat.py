"""Independent numerical Hessian from the heat kernel, without shell expansion."""

from functools import lru_cache

from mpmath import mp

from physics_cas.casimir_shells import check

CTX = mp.clone()
# The direct matter calculation cancels terms through lambda^8 before
# comparing the lambda^10 coefficient against a very narrow rational box.
CTX.dps = 105


@lru_cache(maxsize=4)
def nodes(size):
    u, w = CTX.gauss_quadrature(size, "legendre")
    return tuple((CTX.exp(2 * (a + 1)), 2 * b) for a, b in zip(u, w, strict=True))


def tensor(blocks, lam, signs, angles=(0, 0), phase=(0, 0)):
    """Physical radii and directional derivatives before projection."""
    ctx = CTX
    f = ctx.mpf
    u, v = angles
    out = []
    for index, b in enumerate(blocks):
        a, d, k = b["scheme"]
        p, q = map(f, b["square"])
        w = lam ** b["weight"] * ctx.sqrt(p - q * lam**2)
        for j in range(a):
            for h in range(d):
                z = 2 * ctx.pi * j / a
                zz = 2 * ctx.pi * (j * k + h * a) / (a * d)
                if "shift" in b:
                    z += 2 * ctx.pi * f(b["shift"][0])
                    zz += 2 * ctx.pi * f(b["shift"][1])
                r, du, dv, uu, uv, vv = [f(0)] * 6
                for t, (i, l, m, o, c) in enumerate(b["waves"]):
                    amp = w * f(c)
                    angle = i * u + l * v + m * z + o * zz
                    if signs != "fixed" and index == 1:
                        amp *= 1 if signs[t] == "p" else -1
                        angle += phase[t]
                    x = amp * ctx.cos(angle)
                    y = -amp * ctx.sin(angle)
                    r += x
                    du += i * y
                    dv += l * y
                    uu -= i * i * x
                    uv -= i * l * x
                    vv -= l * l * x
                out.append((r, du, dv, uu, uv, vv))
    return out


def kernel(data, t, sign):
    """Return the full theta product, gradient and Hessian at one heat time."""
    ctx = CTX
    prod = ctx.mpf(1)
    a, b, c, d, e = [ctx.mpf(0)] * 5
    for r, i, j, x, y, z in data:
        arg = ctx.pi * t * ctx.exp(sign * 2 * r)
        if arg > 162:
            continue
        q = ctx.exp(-arg)
        u = v = w = ctx.mpf(0)
        for m in (1, 4, 9, 16, 25, 36, 49):
            if m * arg > 162:
                break
            term = 2 * q**m
            u += term
            v += term * m
            w += term * m * m
        den = 1 + u
        prod *= den
        g = -arg * v / den
        gg = 4 * (g + arg * arg * w / den - g * g)
        g *= sign * 2
        a += g * i
        b += g * j
        c += g * x + gg * i * i
        d += g * y + gg * i * j
        e += g * z + gg * j * j
    return [prod * v for v in (a, b, a * a + c, a * b + d, b * b + e)]


def hessian(blocks, scale_sq, signs="fixed", size=64, **kw):
    # Set t=exp(u), integrate in log time from 0 to 4. Split the Schwinger
    # integral at t=1. Reflect only the short-time half.
    ctx = CTX
    lam = ctx.sqrt(ctx.mpf(scale_sq))
    data = tensor(blocks, lam, signs, **kw)
    vol = ctx.exp(ctx.fsum(row[0] for row in data))
    s = 2 + ctx.mpf(len(data)) / 2
    vec = [ctx.mpf(0)] * 5
    for t, w in nodes(size):
        for sign, mult in ((1, vol * t**s), (-1, t ** (-2))):
            for j, z in enumerate(kernel(data, t, sign)):
                vec[j] -= w * mult * z / (32 * ctx.pi**4)
    return vec


def inside(branch, blocks, square, signs, size=64):
    y = hessian(blocks, square, signs, size=size)
    lam = CTX.sqrt(CTX.mpf(square))
    check(max(map(abs, y[:2])) < CTX.mpf("1e-44"))
    a, b, c = y[2:]
    values = []
    for z in branch["loop"]["directions"]:
        i, j = z["direction"]
        curv = (i * i * a + 2 * i * j * b + j * j * c) / lam ** z["order"]
        lo, hi = map(CTX.mpf, z["curvature"])
        check(lo < curv < hi, "Независимый расчёт теплового ядра вышел за интервал")
        values.append(curv)
    return values


def verify(results):
    rows = {}
    for key in (
        "allscan0",
        "allflip0",
        "allscan1",
        "allflip1",
        "pointBase",
        "pointHigh",
        "late",
        "twoRings",
        "tenMore",
    ):
        r = results[key]
        v = {}
        for k, branch in sorted(r["branches"].items()):
            if key != "allscan0" and k not in ("fixed", "pp"):
                continue
            args = (branch, r["blocks"], r["scale_sq"][1], k)
            first = inside(*args, size=52)
            second = inside(*args, size=72)
            check(
                all(
                    abs(i - j) <= CTX.mpf("1e-14") * max(1, abs(i))
                    for i, j in zip(first, second, strict=True)
                )
            )
            v[k] = [CTX.nstr(a, 12) for a in second]
        rows[key] = v
    return rows
