"""Compile a charged exterior to an inverse problem for the local field density."""

from itertools import product

import sympy as sp

from . import extend_tensor, uplift
from .extend_polynomial import check, describe, fit
from .uplift_system import number

x = sp.Symbol("x")


def source(spec):
    if "uplift" in spec:
        check(set(spec) == {"uplift", "search"})
        run = uplift.study(spec["uplift"])
        search = spec["search"]
        check(
            "patches" in run
            and isinstance(search, dict)
            and set(search) == {"patch", "denominator", "x"}
        )
        label = search["patch"]
        check(isinstance(label, str) and label in run["patches"])
        return run["patches"][label], search
    check(set(spec) == {"circle"})
    raw = spec["circle"]
    check(isinstance(raw, dict) and set(raw) == {"q", "lambda", "denominator", "x"})
    run = uplift.study({"exterior": {k: raw[k] for k in ("q", "lambda")}})
    return run["patches"]["given"], raw


def thresholds(q, lam, probe):
    """Enclose t=6 lambda/(q x^4) on the closed interval, rounding out."""
    P = sp.Poly(x**2 - 2 * x**3 + q * x**4 - lam, x)
    roots = P.intervals(eps=sp.Rational(1, 10**10))
    check(len(roots) == 4 and all(m == 1 for _, m in roots))
    (_, c), (h, _) = roots[1][0], roots[2][0]
    check(c < probe < h and P.eval(probe) > 0, "Укажите точку строго внутри внешней области")
    outer = roots[1][0][0]
    check(outer > 0, "Недостаточная точность изоляции космологического горизонта")
    inner = roots[2][0][1]
    low = 6 * lam / (q * inner**4)
    high = 6 * lam / (q * outer**4)
    # Enclose the exact feasibility margin 6 - 2 t_c + t_h in both directions.
    margin_lo = 6 - 2 * high + low
    margin_hi = 6 - 12 * lam / (q * c**4) + 6 * lam / (q * h**4)
    return (
        {
            "margin": [str(margin_lo), str(margin_hi)],
            "horizons": [list(map(str, b)) for b, _ in roots[1:3]],
            "t_bounds": [str(low), str(high)],
            "point": str(probe),
            "t": str(6 * lam / (q * probe**4)),
            "lapse": str(P.eval(probe)),
        },
        low,
        high,
    )


def search(limit, low, high):
    """Bounded twists, sufficient sign checks on a certified rational enclosure."""
    values = sorted({sp.Rational(i, j) for j in range(1, limit + 1) for i in range(1, 2 * j)})
    options = []
    counts = {"trials": len(values) ** 2, "angular": 0, "electric": 0, "magnetic": 0}
    for a, k in product(values, repeat=2):
        U = 4 - a * a - k * k
        A = 2 + a * a - 2 * k * k
        if U <= 0:
            continue
        counts["angular"] += 1
        if A <= high:
            continue
        counts["electric"] += 1
        if U - A + low <= 0:
            continue
        counts["magnetic"] += 1
        options.append((a, k))
    options.sort(key=lambda p: (max(u.q for u in p), sum(u.q for u in p), *p))
    counts["admitted"] = [[str(a), str(k)] for a, k in options]
    return counts, options


def interior_twist(low, high):
    """Look inside the open feasible strip even if the preferred grid is empty."""
    if 6 - 2 * high + low <= 0:
        return None
    # k -> 0, a² just above high-2+2k². Keep rational input within parser limits.
    for i in range(1, 18):
        scale = 2**i
        k = sp.Rational(1, scale)
        a = (sp.floor(sp.sqrt(high - 2 + 2 * k**2) * scale) + 1) / scale
        A = 2 + a**2 - 2 * k**2
        U = 4 - a**2 - k**2
        if high < A and A - U < low:
            return a, k
    return None


def inverse(A, U):
    """x=d E/sqrt(2 Lambda), b=B/sqrt(2 Lambda)."""
    return {
        "variables": ["X", "B"],
        "degree": 4,
        "parameter": "s",
        "paths": [
            {
                "at": [f"({A})*s-1/s", "s"],
                "data": [[f"({A - U / 2})*s^2-2"], ["s", "X"], [f"({A - U})*s-1/s", "B"]],
            }
        ],
    }


def construct(a, k, low, high, point):
    A = 2 + a**2 - 2 * k**2
    U = 4 - a**2 - k**2
    d = a * U / k
    data = {
        "a": str(a),
        "k": str(k),
        "A": str(A),
        "U": str(U),
        "C": str(U - A),
        "d": str(d),
        "chern": str(-a * d / 2),
    }
    program = inverse(A, U)
    run = fit(program)
    family = describe(run)
    X, B = run.variables
    s = run.parameter
    path = run.paths[0]
    base = run.density(run.particular)
    delta = run.density(run.kernel[0])
    check(len(run.kernel) == 1 and run.on(path, base, (X, X)) == 0)
    # Normalize the free coefficient by W_XX/s². Do not assume a squared relation.
    normal = sp.cancel(run.on(path, delta, (X, X)) / s**2)
    check(normal.is_Rational and normal != 0)
    direction = sp.factor(delta / normal)
    check(sp.expand(direction - (B * X - A * B**2 + 1) ** 2 / 2) == 0)
    rejected = describe(fit(program | {"even": ["X", "B"]}))
    check(rejected["status"] == "excluded")
    # J = U - rho*(A+t)^2/t. Convexity gives the worst endpoint.
    cap = min(U * t / (A + t) ** 2 for t in (low, high))
    rho = 1 / (sp.floor(1 / cap) + 1)
    laws = []
    for coef in [rho, rho / 2]:
        density = sp.expand(base + coef * direction)
        for wrt, goal in path.data:
            check(sp.cancel(run.on(path, density, wrt) - goal) == 0)
        w = run.on(path, density, (X, X))
        j = -run.on(path, density, (B, B))
        check(
            sp.cancel(w - coef * s**2) == 0 and sp.cancel(j + coef * (A * s + 1 / s) ** 2 - U) == 0
        )
        speed = sp.cancel(s / (path.at[0] * w))
        t = sp.Rational(point["t"])
        value = sp.cancel(speed.subs(s, 1 / sp.sqrt(t)))
        check(value == t / (coef * (A - t)) and (t <= 2 or value > 8))
        laws.append(
            {
                "rho": str(coef),
                "density": str(density),
                "kinetic": str(w),
                "stiffness": str(sp.factor(j)),
                "min_stiffness_bound": str(U * (1 - coef / cap)),
                "fibre_speed_squared": str(value),
            }
        )
    return {
        "parameters": data,
        "program": program,
        "family": family,
        "even_quartic": rejected,
        "direction": str(direction),
        "rho_cap": str(cap),
        "actions": laws,
        "speed_obstruction": {
            "threshold_t": "2",
            "strict_speed_squared_bound": "8",
            "point_in_obstructed_region": bool(sp.Rational(point["t"]) > 2),
        },
    }


def circle(spec):
    patch, search_spec = source(spec)
    limit = search_spec["denominator"]
    check(type(limit) is int and 1 <= limit <= 12)
    q, lam = number(patch["q"]), number(patch["lambda"])
    interval, low, high = thresholds(q, lam, number(search_spec["x"]))
    data = {"patch": patch, "interval": interval}
    if patch["status"] == "no_torus":
        return data | {"status": "geometry_excluded"}
    counts, options = search(limit, low, high)
    data["search"] = counts
    if sp.Rational(interval["margin"][1]) <= 0:
        check(not options)
        return data | {"status": "matter_excluded"}
    selected = options[0] if options else interior_twist(low, high)
    if selected is None:
        return data | {"status": "no_certified_twist"}
    data["selection"] = "grid" if options else "dyadic"
    result = construct(*selected, low, high, interval)
    return data | result | {"status": "superluminal", "tensor": dict(extend_tensor.geometry())}


def transfer(model, tests):
    """Keep the theory, flux ratios and dimensionful Lambda fixed. Vary Q and M."""
    check("actions" in model and isinstance(tests, list) and 1 <= len(tests) <= 16)
    p = model["parameters"]
    A, U = map(sp.Rational, (p["A"], p["U"]))
    out = []
    for trial in tests:
        check(isinstance(trial, dict) and set(trial) == {"q", "lambda", "x"})
        q, lam, position = [number(trial[k]) for k in ("q", "lambda", "x")]
        patch = uplift.study({"exterior": {"q": trial["q"], "lambda": trial["lambda"]}})["patches"][
            "given"
        ]
        interval, low, high = thresholds(q, lam, position)
        t = sp.Rational(interval["t"])
        item = {
            "point": trial,
            "interval": interval,
            "geometry": patch["status"],
            "electric": str(A - t),
            "magnetic": str(U - A + t),
        }
        if t >= A:
            item["status"] = "electric_failure"
        elif U - A + t <= 0:
            item["status"] = "magnetic_failure"
        else:
            item["actions"] = []
            for row in model["actions"]:
                rho = sp.Rational(row["rho"])
                j = min(U - rho * (A + s) ** 2 / s for s in (low, high))
                speed = t / ((A - t) * rho)
                item["actions"].append(
                    {
                        "rho": str(rho),
                        "min_stiffness_bound": str(j),
                        "fibre_speed_squared": str(speed),
                    }
                )
            positive = (
                high < A
                and U - A + low > 0
                and all(sp.Rational(z["min_stiffness_bound"]) > 0 for z in item["actions"])
            )
            item["status"] = "positive_superluminal" if positive else "not_certified"
        out.append(item)
    return out
