"""Global lower bounds and force envelopes from a two-angle Casimir spectrum."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from .casimir_bounds import exp_interval, majorant, radii, scale_range
from .casimir_profiles import Block
from .casimir_shells import check, lower, prefactor, relative, spectrum, upper
from .evolve_model import root
from .radiative_series import coefficients
from .vacuum_series import Box, walks


def lengths(axis, wave):
    """Absolute projections onto the leading frequency and its orthogonal complement."""
    a, b = axis
    i, j = wave
    norm = root(Q(a * a + b * b))
    return tuple(Box(t / norm.hi, t / norm.lo) for t in (abs(i * a + j * b), abs(a * j - b * i)))


def frame(rows):
    if not rows:
        return None
    d = min(k for k, _, _ in rows)
    main = [(i, j) for k, i, j in rows if k == d]
    if len(main) == 2 and d in (3, 4, 5):
        (a, b), (i, j) = main
        if a * j != b * i:
            return d, d, None
    if len(main) != 1 or d not in (3, 4):
        return None
    a, b = main[0]
    e = min((k for k, i, j in rows if i * b != j * a), default=0)
    if e != 5 or any(d < k < e for k, i, j in rows):
        return None
    return d, e, (a, b)


def speeds(blocks, axis):
    sx = sy = Q(0)
    for b in blocks:
        for u, v, *_ in b.terms:
            x, y = lengths(axis, (u + v, v - u))
            sx = max(sx, x.hi / b.weight)
            sy = max(sy, y.hi / b.weight)
    return upper(sx), upper(sy)


def matter(cap, hi, group, first):
    """First two absolute moments of the 083 term per lambda^(2*first).

    Each signed walk of k steps has norm at most sqrt(2)*k after rotation.
    Each term is bounded by its full unprojected multinomial sum.
    """
    z = 4 * cap
    check(first >= 3 and z * hi**2 <= Q(1, 4))
    common = group.order * exp_interval(Box(Q(0), 4 * hi**2)).hi / factorial(first)
    base = common * z**first
    # Ratio of k^2 z^k/k! terms, for k>=first.
    q = (first + 1) * z * hi**2 / first**2
    check(q < 1)
    # At the first order retain just the surviving walks. Their trace
    # bounds the first moment too, since every nonzero frequency has norm >= 1.
    trace = sum(w[0] + w[2] for _, _, w in walks(group, first))
    head = common * (cap + 1) ** first * trace
    ans = []
    for j in (1, 2):
        all_terms = base * (root(Q(2)).hi * first) ** j
        ans.append(upper(min(head, all_terms) + all_terms * q / (1 - q)))
    return tuple(ans)


def add(total, t, x, y, neg):
    # Include both signs of a conjugate pair in t. All quantities nonnegative.
    for k, c in zip(
        ("mass", "fx", "fy", "xx", "xy", "yy"), (1, x, y, x * x, x * y, y * y), strict=True
    ):
        total[k] = total.get(k, Q(0)) + t * c
    for k, c in zip(("loss", "lx", "ly"), (1, x * x, y * y), strict=True):
        total[k] = total.get(k, Q(0)) + neg * c


def absorb(modes, axis, d, e, hi):
    """Pay for adverse soft harmonics with two positive reference waves.

    For w = m h ± v use 1-cos(w) <= 5 m² (1-cos h) + 5/4 (1-cos v).
    Only the energy inequality is changed. Forces still use all signed modes.
    """
    a, b = axis
    if Q(modes[0]["value"][0]) <= 0:
        return None
    pool = [row for row in modes[1:] if Q(row["value"][0]) > 0]
    lower_bounds = [Q(row["value"][0]) for row in modes]
    used = []
    for i, row in enumerate(modes[1:], 1):
        cost = -lower_bounds[i]
        if cost <= 0:
            continue
        x, y = row["wave"]
        choices = []
        for mode in pool:
            j = modes.index(mode)
            r, t = mode["wave"]
            for sign in (1, -1):
                m = Q((x - sign * r) * a + (y - sign * t) * b, a * a + b * b)
                if m.denominator != 1 or (m * a + sign * r, m * b + sign * t) != (x, y):
                    continue
                if lower_bounds[j] >= Q(5, 4) * cost:
                    choices.append((abs(m), j, int(m), sign))
        if not choices:
            return None
        _, j, m, sign = min(choices)
        lower_bounds[i] = Q(0)
        lower_bounds[j] -= Q(5, 4) * cost
        lower_bounds[0] -= 5 * m * m * cost * hi ** (e - d)
        used.append([i, j, m, sign, str(cost)])
    if lower_bounds[0] <= 0:
        return None
    return {"positive": list(map(str, lower_bounds)), "absorbed": used}


@lru_cache(maxsize=256)
def series(blocks, x, sign, cut, stop):
    n = sum(b.group.order for b in blocks)
    hi = scale_range(x).hi
    # cos coefficients of C(theta)-C(0) in the convention 1-cos.
    mul = (prefactor(n) * exp_interval(x.scale(-blocks[0].group.order))).scale(sign)
    rows = {
        (k, i + j, j - i): relative(w * mul)
        for (k, i, j), w in coefficients(blocks, x, stop, cut).items()
    }
    f = frame(rows)
    if f is None:
        return {"status": "shape"}
    d, e, axis = f
    if axis is None:
        sx = sy = upper(
            max(root(Q(2 * (i * i + j * j))).hi / b.weight for b in blocks for i, j, *_ in b.terms)
        )
    else:
        sx, sy = speeds(blocks, axis)
    finite, tail = spectrum(n, cut)
    rs = radii(blocks, n, hi)

    def error(k, v):
        # For one coefficient of degree k, or for an entire tail starting
        # at k. Remove the k² of the second-derivative majorant.
        return upper(v * mul.absolute().hi * Q(majorant(rs, Q(1), k)["bound"]) / k**2)

    shell = {k: error(k, tail) for k in range(d, stop + 1)}
    after = error(stop + 1, finite.hi + tail)
    large = {}
    for k in range(e + 1, stop + 2):
        t = (after if k == stop + 1 else shell[k]) * hi ** (k - e - 1)
        add(large, t, k * sx, k * sy, t)
    modes = []
    for (k, i, j), a in sorted(rows.items()):
        if axis is None:
            px = py = root(Q(i * i + j * j))
        else:
            px, py = lengths(axis, (i, j))
        if k <= e:
            c = relative(a + Box(-shell[k], shell[k]))
            modes.append({"degree": k, "wave": [i, j], "value": c.record()})
        else:
            t = hi ** (k - e - 1)
            add(large, t * a.absolute().hi, px.hi, py.hi, t * max(0, -a.lo))
    support = absorb(modes, axis, d, e, hi) if axis is not None else {}
    if support is None:
        return {"status": "coefficient", "modes": modes}
    return support | {
        "status": "bounded",
        "dimension": n,
        "d": d,
        "e": e,
        "axis": list(axis) if axis is not None else None,
        "modes": modes,
        "speeds": [str(sx), str(sy)],
        "stop": stop,
        "shell": {str(k): str(t) for k, t in shell.items()},
        "after": str(after),
        "rest": {k: str(upper(t)) for k, t in sorted(large.items())},
    }


def compile_spectrum(row, x, sign, cut, stop):
    blocks = tuple(Block.parse(b, x.hi) for b in row["blocks"])
    return series(blocks, x, sign, cut, stop)


def estimates(data, hi, phase, soft, share):
    """On |length*x|<=phase, max |v_i*y|<=soft, support a quadratic lower bound.

    Outside the rectangle the negative tail is bounded by a scalar. The
    absolute force bounds exclude the leading term of degree d.
    """
    d, e = data["d"], data["e"]
    axis = data["axis"]
    q = sum(t * t for t in axis)
    h = root(Q(q)).lo
    large = {k: Q(v) for k, v in data["rest"].items()}
    force = {k: large[k] * hi for k in ("fx", "fy", "xy", "yy")}
    a = q * Q(data["positive"][0])
    hx = a * (1 - phase**2 / 12)
    by = vmax = Q(0)
    for row, amount in zip(data["modes"][1:], data["positive"][1:], strict=True):
        check(row["degree"] == e)
        u, v = lengths(axis, row["wave"])
        lo, up = Q(amount), max(abs(Q(v)) for v in row["value"])
        force["fx"] += up * u.hi
        force["fy"] += up * v.hi
        force["xy"] += up * u.hi * v.hi
        force["yy"] += up * v.hi**2
        if not v.hi or not lo:
            continue
        vmax = max(vmax, v.hi)
        extent = soft + u.hi * phase / h
        if extent > 3:
            return None
        # For |z|<=3, 2(1-cos z)>= 2 z²/5. The penalty for dropping
        # the cross term uses a LOWER coefficient after dropping the surplus.
        c = max(Q(2, 5), 1 - extent**2 / 12) * lo
        r = share if u.hi else Q(0)
        by += c * (1 - r) * v.lo**2
        if r:
            hx -= c * (1 / r - 1) * u.hi**2 * hi ** (e - d)
    hx -= 2 * large["lx"] * hi ** (e + 1 - d)
    by -= 2 * large["ly"] * hi
    if hx <= 0 or by <= 0 or not vmax:
        return None
    return {
        "a": lower(a),
        "kx": lower(hx),
        "ky": lower(by),
        "q": q,
        "mx": phase,
        "vmax": upper(vmax),
        "my": soft,
        "loss": large["loss"],
        **{k: upper(t) for k, t in force.items()},
    }
