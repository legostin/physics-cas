"""Compare a projected Casimir curvature with the exponential model of study 083."""

from fractions import Fraction as Q
from math import factorial

from .casimir_bounds import exp_interval, scale_range, unpack
from .casimir_profiles import ZERO
from .casimir_shells import check, lower, relative, upper
from .evolve_model import outward, root
from .levels_models import number
from .shield_fourier import Group
from .vacuum_series import Box, walks


def vacuum_matrix(g, D, x):
    """Hessian along (1,1), (−1,1), and the mixed entry in this basis.

    A half turn on the negative exponential turns every surviving term positive
    before applying its signed mixed moment.
    """
    check(
        (D.lo > 1 and (0, Q(1, 2)) in g.nodes()) or (D.hi < -1 and (Q(1, 2), 0) in g.nodes()),
        "Нужен сдвиг на половину оборота",
    )
    a = Box(D.lo - 1, D.hi - 1).absolute()
    b = Box(D.lo + 1, D.hi + 1).absolute()
    cap = 4 * D.absolute().hi
    check(cap * x.hi <= Q(1, 4))
    length = 14
    exp = exp_interval(x.scale(4))
    rows = []
    for h in range(3):
        terms = {}
        for k in range(1, length + 1):
            for i, j, w in walks(g, k):
                if w[h]:
                    t = a.power(i) * b.power(j)
                    terms[k] = terms.get(k, ZERO) + t.scale(Q(w[h] * g.order, factorial(k)))
        first = min(terms, default=length + 1)
        value = ZERO
        for k, v in terms.items():
            value += v * x.power(k - first)
        l = length + 1
        error = 2 * g.order * l * l * cap**l * x.hi ** (l - first) / factorial(l)
        value = outward((value + Box(-error if h == 1 else Q(0), error)) * exp)
        rows.append({"order": 2 * first, "curvature": value.record()})
    return rows


def split(entry):
    return entry["order"], unpack(entry["curvature"])


def scaled(row, order, lam):
    k, v = split(row)
    return v * lam.power(k - order)


def combine(vrow, crow, amount, lam):
    if amount == 0:
        return vrow.copy()
    k = min(vrow["order"], crow["order"])
    v = scaled(vrow, k, lam) + scaled(crow, k, lam).scale(amount)
    return {"order": k, "curvature": relative(v).record()}


def full(vac, loop, amount, lam):
    a, c, p, m = loop["directions"]
    # The rotated mixed entry is VV-UU.
    d = min(a["order"], c["order"])
    q = {"order": d, "curvature": (scaled(c, d, lam) - scaled(a, d, lam)).record()}
    return joint(vac, (p, q, m), amount, lam)


def joint(vac, rotated, amount, lam):
    out = [combine(v, e, amount, lam) for v, e in zip(vac, rotated, strict=True)]
    (i, x), (j, y), (k, z) = map(split, out)
    o = min(i + k, 2 * j)
    h = relative((x * z * lam.power(i + k - o)) - (y.absolute().power(2) * lam.power(2 * j - o)))
    if x.lo > 0 and h.lo > 0:
        status = "minimum"
    elif x.hi < 0 and h.lo > 0:
        status = "maximum"
    elif h.hi < 0 or (x.hi < 0 and z.lo > 0) or (z.hi < 0 and x.lo > 0):
        status = "saddle"
    elif x.hi < 0 or z.hi < 0:
        status = "negative"
    else:
        status = "open"
    return {"entries": out, "det_order": o, "determinant": h.record(), "status": status}


def fourth(x):
    return Box(root(root(x.lo).lo).lo, root(root(x.hi).hi).hi)


def necessary(v, c, count, lam):
    # A strictly positive Hessian requires ratio^4 < (A / (-g C)) lambda^(i-j).
    i, a = split(v)
    j, b = split(c)
    b = b.scale(-count)
    if b.lo <= 0 or a.lo <= 0:
        return None
    z = Box(a.lo / b.hi, a.hi / b.lo)
    rel = fourth(z)
    d = i - j
    if d >= 0:
        edge = fourth(z.scale(lam.hi**d))
    elif not lam.lo:
        return None
    else:
        edge = fourth(z.scale(lam.lo**d))
    return {"delta": d, "factor": rel.record(), "upper": str(edge.hi)}


def clock(total, lam, demand, difference=None):
    if total["status"] != "minimum":
        return {"test": "open" if total["status"] == "open" else "unstable"}
    if demand is None:
        return {"test": "stable"}
    a, _, c = total["entries"]
    d = min(a["order"], c["order"])
    gap = (scaled(a, d, lam) - scaled(c, d, lam)).absolute()
    if difference is not None:
        d, diff = split(difference)
        gap = diff.absolute()
    j = total["det_order"]
    o = min(2 * d, j)
    det = unpack(total["determinant"])
    excess = relative(
        (det * lam.power(j - o)).scale(4 * (demand**2 - 1)) - gap.power(2) * lam.power(2 * d - o)
    )
    test = "clock" if excess.lo > 0 else "passes" if excess.hi <= 0 else "open"
    out = {"test": test, "order": o, "excess": excess.record(), "demand": str(demand)}
    # Avoid losing a factor of the larger diagonal twice on a wide D interval.
    # 4 q² min(A,C) <= max(A,C) is sufficient for the necessary test.
    if test == "open" and demand >= 1:
        base = min(a["order"], c["order"])
        ac = [scaled(v, base, lam) for v in (a, c)]
        top = max(t.lo for t in ac)
        low = min(t.hi for t in ac)
        if top > 0 and 4 * demand**2 * low <= top:
            out.update(test="passes", diagonal=[str(top), str(low)])
    return out


def clock_cap(vac, loop, count, lam, demand):
    # det(V+tC) >= t² det(C) for V,C positive semidefinite.
    # In the two diagonal directions det(C) is four times the UV determinant.
    z = loop["matrix"]
    if not count or demand is None or demand <= 1:
        return None
    if z["status"] != ("minimum" if count > 0 else "maximum"):
        return None
    p, m = loop["directions"][2:]
    d = z["order"]
    k = min(vac[0]["order"], vac[2]["order"])
    if k < d:
        return None
    det = unpack(z["determinant"])
    if det.lo <= 0:
        return None
    gap = upper((scaled(p, d, lam) - scaled(m, d, lam)).absolute().hi)
    ref = upper((scaled(vac[0], k, lam) - scaled(vac[2], k, lam)).absolute().hi)
    radicand = 16 * det.lo * (demand**2 - 1)
    den = lower(root(radicand).lo - gap)
    if den <= 0:
        return None
    u = ref / (abs(count) * den)
    factor = root(root(u).hi).hi
    cap = root(root(u * lam.hi ** (k - d)).hi).hi
    return {
        "reference": str(ref),
        "gap": str(gap),
        "radicand": str(radicand),
        "margin": str(den),
        "delta": k - d,
        "factor": str(factor),
        "upper": str(cap),
    }


def compare(loop, spec, x, allowed=None, demand=None):
    check(isinstance(spec, dict) and spec.keys() == {"scheme", "coupling", "count", "ratio"})
    g = Group.parse(spec["scheme"])
    check(g.order <= 32)
    t = spec["coupling"]
    check(isinstance(t, list) and len(t) == 2)
    D = Box(*map(number, t))
    if allowed is not None:
        target, interval = allowed
        check(
            g == target and interval.lo <= D.lo <= D.hi <= interval.hi,
            "Группа или интервал связи не совпадает с расчётом вакуума",
        )
    count = spec["count"]
    ratio = number(spec["ratio"])
    check(type(count) is int and abs(count) <= 10**6 and 0 <= ratio <= 10**12)
    vac = vacuum_matrix(g, D, x)
    lam = scale_range(x)
    bounds = []
    for v, c in zip((vac[0], vac[2]), loop["directions"][2:], strict=True):
        ans = necessary(v, c, count, lam)
        if ans:
            bounds.append(ans | {"direction": c["direction"]})
    bounds.sort(key=lambda z: Q(z["upper"]))
    total = full(vac, loop, count * ratio**4, lam)
    d = {"vacuum": vac, "necessary": bounds, "total": total, "clock": clock(total, lam, demand)}
    extra = clock_cap(vac, loop, count, lam, demand)
    if extra is not None:
        d["clock_cap"] = extra
    if bounds or extra:
        cap = min(Q(v["upper"]) for v in bounds + ([extra] if extra else []))
        d["upper"] = str(cap)
        d["outside"] = ratio > cap
    return d
