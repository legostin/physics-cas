"""Independent finite-angle heat integral and dimensional checks."""

from fractions import Fraction as Q

from physics_cas.casimir_shells import check

from .casimir_heat import CTX, hessian, nodes, tensor
from .exposure_inputs import exports


def potential(blocks, lam, angles, size):
    """Subtract the two theta products before integration, including both dual charts."""
    a, b = [tensor(blocks, lam, "fixed", angles=p) for p in [angles, (0, 0)]]
    ctx = CTX
    s = 2 + ctx.mpf(len(a)) / 2
    vol = ctx.exp(ctx.fsum(r[0] for r in a))
    total = ctx.mpf(0)
    for t, w in nodes(size):
        for sign, weight in ((1, vol * t**s), (-1, t ** (-2))):

            def theta(z, t=t, sign=sign):
                return ctx.fprod(
                    ctx.jtheta(3, 0, ctx.exp(-ctx.pi * t * ctx.exp(2 * sign * r[0]))) for r in z
                )

            total -= w * weight * (theta(a) - theta(b)) / (32 * ctx.pi**4)
    return total


def evaluate(blocks, sign, lam, x, y, size):
    angles = (x - y, x + y)
    z = potential(blocks, lam, angles, size)
    a, b, u, v, w = hessian(blocks, lam**2, angles=angles, size=size)
    return [sign * t for t in (z, a + b, b - a, u + 2 * v + w, w - u, u - 2 * v + w)]


def compare(blocks, sign, case, index):
    s = case["spectrum"]
    f = CTX.mpf
    lam = f("1/200" if index % 2 == 0 else "1/1000000")
    x, y = f(11 + index) / 13, -f(17 + 3 * index) / 19
    a = evaluate(blocks, sign, lam, x, y, 48)
    b = evaluate(blocks, sign, lam, x, y, 72)
    check(
        all(abs(u - v) < f("1e-12") * max(abs(v), lam ** s["e"]) for u, v in zip(a, b, strict=True))
    )
    approx = [f(0)] * 6
    err = [f(0)] * 6
    for mode in s["modes"]:
        i, j = mode["wave"]
        lo, hi = map(f, mode["value"])
        t = i * x + j * y
        r, u = CTX.sin(t), CTX.cos(t)
        for k, w in enumerate((1 - u, i * r, j * r, i * i * u, i * j * u, j * j * u)):
            scale = w * lam ** mode["degree"] / 2
            approx[k] += (lo + hi) * scale
            err[k] += (hi - lo) * abs(scale)
    rest = {k: f(v) for k, v in s["rest"].items()}
    # Absolute first and second moments in any orthonormal frame.
    m = 2 * rest["mass"]
    p = rest["fx"] + rest["fy"]
    h = rest["xx"] + 2 * rest["xy"] + rest["yy"]
    for u, v, e, r in zip(b, approx, err, (m, p, p, h, h, h), strict=True):
        check(
            abs(u - v) <= e + r * lam ** (s["e"] + 1),
            "Значение или производная вне спектральной оценки",
        )
    return {
        "id": case["id"],
        "angles": [str(Q(11 + index, 13)), str(Q(-17 - 3 * index, 19))],
        "scale": CTX.nstr(lam, 4),
        "normalized": [CTX.nstr(t / lam ** s["d"], 12) for t in b],
    }


def convert(n, m, g, spec):
    f = CTX.mpf
    hbar = f("6.62607015e-34") / (2 * CTX.pi)
    M = f(m) / CTX.root(g, 4)
    planck_sq = hbar * 299792458**5 / (8 * CTX.pi * f(spec["gravity"]) * f("1.602176634e-19") ** 2)
    volume = (2 * CTX.pi / M) ** n * CTX.exp(-10 * f(spec["scale"][1]) ** 2)
    a = CTX.root(planck_sq / volume, n + 2)
    return a, a * (2 * CTX.pi) ** (f(n) / (n + 2))


def gravity(t):
    spec = t["input"]
    for key, item in t["gravity"]["dimensions"].items():
        n = int(key)
        rows = [r for r in t["rows"] if r["dimension"] == n]
        m = max(r["limit"]["upper_ev"] for r in rows)
        check(m == item["upper_ev"])

        def verify(row, mass, g, n=n):
            for k, v in zip(
                ["reduced_ev", "conventional_ev"], convert(n, mass, g, spec), strict=True
            ):
                check(row[k] - 1 < v <= row[k])

        verify(item["minimal"], m, 1)
        verify(item["initial"], item["motion_ev"], 1)
        if spec["source"]["sign"] == 1:
            g = (n + 4) * (n + 1) // 2
            q = item["graviton"]
            check(g == q["count"])
            verify(q, m, g)
            data = q["if_below_reduced"]
            check(data["upper_ev"] == item["motion_ev"])
            verify(data, data["upper_ev"], g)
            # Dbar(mu)/mu decreases. Any newly stabilized phase with
            # H<=Dbar is impossible above the stated strict ceiling.
            v = data["stability_ev"]
            check((convert(n, v, g, spec)[0] / v) ** 4 < CTX.mpf(item["weight_min"]))


def audit(results):
    samples = {}
    for i, (key, (source, _, _)) in enumerate(exports().items()):
        t = results[key]
        gravity(t)
        sign = t["input"]["source"]["sign"]
        models = {tuple(r["id"]): r["blocks"] for r in results[source]["rows"]}
        keep = [r for r in t["rows"] if "spectrum" in r]
        if i:
            keep = keep[i::6]
        samples[key] = [
            compare(models[tuple(r["id"])], sign, r, j + 2 * i) for j, r in enumerate(keep)
        ]
    return samples
