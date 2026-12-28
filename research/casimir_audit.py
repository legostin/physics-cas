"""Direct derivatives of the exponential ansatz and independent one-loop controls."""

from fractions import Fraction as Q

from physics_cas.casimir_bounds import unpack
from physics_cas.casimir_masses import compare
from physics_cas.casimir_shells import check, prefactor, spectrum

from .casimir_heat import CTX, hessian, verify
from .casimir_momentum import select, test_momentum
from .evolve_inputs import request


def matter(spec, D, x):
    # Differentiate the unsummed exponentials at the visible origin.
    ctx = CTX
    a, b, k = spec
    h = [ctx.mpf(0)] * 3
    for i in range(a):
        for j in range(b):
            u = 2 * ctx.pi * i / a
            v = 2 * ctx.pi * (j * a + i * k) / (a * b)
            c = 2 * x * (D - 1)
            d = -2 * x * (D + 1)
            f = -ctx.exp(4 * x + c * ctx.cos(u) + d * ctx.cos(v))
            p, q = -c * ctx.sin(u), -d * ctx.sin(v)
            h[0] += f * (p * p - c * ctx.cos(u))
            h[1] += f * p * q
            h[2] += f * (q * q - d * ctx.cos(v))
    uu, uv, vv = h
    return (uu + 2 * uv + vv, vv - uu, uu - 2 * uv + vv)


def det(j):
    a, b, c = j
    return a * c - b * b


def contains(entries, values, lam):
    for d, v in zip(entries, values, strict=True):
        lo, hi = map(CTX.mpf, d["curvature"])
        u = v / lam ** d["order"]
        check(lo <= u <= hi)


def transition(r, name):
    ctx = CTX
    spec = r["input"]["sector"]
    d1, d2 = spec["coupling"]
    row = request(name)["sector"]
    check(d1 == d2 == row["D"] and spec["scheme"] == row["scheme"])
    check(Q(r["scale_sq"][1]) == Q(row["scale"]) ** 2)
    x = ctx.mpf(r["scale_sq"][1])
    lam = ctx.sqrt(x)
    v = matter(spec["scheme"], d1, x)
    _, _, a, b, c = hessian(r["blocks"], r["scale_sq"][1], size=72)
    u = (a + 2 * b + c, c - a, a - 2 * b + c)
    t = r["branches"]["fixed"]["comparison"]
    contains(t["vacuum"], v, lam)
    contains(t["total"]["entries"], [s + w for s, w in zip(u, v, strict=True)], lam)
    f, g = det(v), det(u)
    h = u[0] * v[2] + u[2] * v[0] - 2 * u[1] * v[1]
    check(f > 0 and g > 0 and h < 0)
    z = 2 * f / (-h + ctx.sqrt(h * h - 4 * f * g))
    estimate = ctx.sqrt(ctx.sqrt(z)) * row["height_ev"]
    bound = Q(t["upper"]) * row["height_ev"]
    check(estimate < ctx.mpf(str(bound)))
    return {
        "height_ev": row["height_ev"],
        "scale": row["scale"],
        "upper_ev": str(bound),
        "heat_first_root_ev": ctx.nstr(estimate, 12),
    }


def all_signs(results):
    # Re-evaluate the same mass test with a unit of the opposite statistics.
    # No heat integral has to be repeated when the full spectra match.
    out = {}
    classes = {}
    for name in [k for k in results if k.startswith("all")]:
        r = results[name]
        q = r["input"]["sector"]
        demand = Q(r["branches"]["mm"]["comparison"]["clock"]["demand"])
        y = unpack(r["scale_sq"])
        targets = {}
        for count in (1, -1):
            rows = {}
            for k, branch in sorted(r["branches"].items()):
                t = compare(branch["loop"], q | {"count": count}, y, demand=demand)
                check(t["outside"])
                rows[k] = t["upper"]
                classes[f"{name}/{count}/{k}"] = select(t)
                if count == 1:
                    check(t == branch["comparison"])
                if count == -1 and name == "allscan0":
                    check(t == results["negative"]["branches"][k]["comparison"])
            targets[str(count)] = rows
        out[name] = targets
    worst = max(Q(u) for d in out.values() for row in d.values() for u in row.values())
    check(len(out) == 8 and worst < Q("0.0161"))
    return out, str(worst), test_momentum(classes, results)


def audit(results):
    ctx = CTX
    factor = prefactor(1)
    finite, tail = spectrum(1, 96)
    low = ctx.mpf(str(factor.lo * finite.lo))
    high = ctx.mpf(str(factor.hi * (finite.hi + tail)))
    exact = 3 * ctx.zeta(5) / (64 * ctx.pi**6)
    check(low < exact < high)
    bounds, cap, momentum = all_signs(results)
    data = {
        "momentum": momentum,
        "control_5D": ctx.nstr(exact, 14),
        "statistics": bounds,
        "upper": cap,
        "heat": verify(results),
    }
    for key, k in (("base", "Base"), ("high", "High")):
        z = transition(results["point" + k], key)
        low, high = (119, 121) if key == "base" else (55, 56)
        for s, n in (("lower", low), ("upper", high)):
            check(Q(results[s + k]["input"]["sector"]["ratio"]) * z["height_ev"] == n)
        check(low < Q(z["heat_first_root_ev"]) < Q(z["upper_ev"]) < high)
        data[key] = z | {"bracket_ev": [low, high]}
    return data
