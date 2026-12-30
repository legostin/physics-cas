"""Attach universal bounds for a correlated potential to the detected rotations."""

from fractions import Fraction as Q
from math import comb, factorial

from . import polygon
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = tuple(
    "Polygon." + t
    for t in (
        "mean",
        "pure",
        "half",
        "walk",
        "walk_nonneg",
        "below",
        "path",
        "leading",
        "node",
        "series_node",
        "series",
        "step_sign",
        "response_bound",
        "partialA",
        "partialB",
        "first_paired",
        "mixed_paired",
        "unchanged",
        "mixing",
        "tangent",
        "rotation",
        "invariant",
        "rotation_angle",
        "prime_counts",
        "prime_moment",
        "increase",
        "uniform",
        "window",
        "conic",
        "quadratic",
        "generators",
    )
)


def arithmetic(p, m, u):
    a, b = map(rat, (u["odd"], u["even"]))
    l, h = map(rat, u["A"])
    c, d = map(rat, u["E"])
    x, y = map(rat, u["gap"])
    s, low, t = map(rat, (u["s_max"], u["floor"], u["tail"]))
    j = u["order"] + 1
    facts(
        p,
        [
            f"0<{s} ∧ {s}≤1",
            f"0<{a} ∧ 0<{b}",
            f"{t}*{factorial(j)}=2*{j}^3",
            f"2*{(j + 1) ** 2}*{s} ≤ {j}^3",
            f"0<{low} ∧ {low}≤1",
            f"{low}*{a}≤{a}-{s}^{m}*{d}",
        ],
    )
    odd, even = [], []
    for k, c0 in u["finite"]:
        v = sum(comb(k, i) * (k - 2 * i) ** 2 for i in range(k + 1) if (k - 2 * i) % m == 0)
        q = rat(c0)
        facts(p, [f"{q}*2^{k + 1}*{factorial(k)}={v}"])
        if k % 2:
            odd.append(f"{q}*{k - 2}*{s}^{k - m}")
        else:
            even.append(f"2*{q}*{s}^{k - 2 * m}")
    facts(
        p,
        [
            "+".join(odd + [f"{t}*{s}^{j - m}"]) + f" ≤ {h}",
            "+".join(even + [f"{t}*{s}^{j - 2 * m}"]) + f" ≤ {d}",
            f"0<{l} ∧ {l} ≤ {a}*(" + "+".join(f"{low}^{i}" for i in range(m - 2)) + ")",
            f"0<{c} ∧ {c} ≤ {b}*(1+{low}^{2 * m - 2})",
            f"{x}*{h}={c} ∧ {y}*{l}={d}",
            f"{rat(u['limit'])}*{a}*{m - 2}=2*{b}",
        ],
    )


def sign(p, m, r):
    v = r["response"]
    a, b = map(Q, v["canonical"])
    u = r["root"]
    c, t, s, d = map(rat, (u["odd"], u["even"], u["s_max"], u["E"][1]))
    facts(p, [f"{rat(a)}≤{rat(b)}"])
    if not v["lower"]:
        return
    k = rat(v["lower"])
    facts(p, [f"0<{k}"])
    if b < -1:
        p.claim(f"Polygon.Guaranteed {m} {rat(-b)} {k}", "apply Polygon.uniform\n  decide +kernel")
    elif b == -1:
        facts(p, [f"{k}=2*{t}"])
    elif a > 0:
        facts(p, [f"{k}=({c}-{d}*{s}^{m}/2)*{rat(a)}"])
    else:
        facts(p, [f"{k}={rat(-b)}*((1+{rat(a)})*{c}-{s}^{m}*{d})"])


def certificate(report):
    r = polygon.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 8000000\nset_option maxRecDepth 24000")
    n, b, _ = r["scheme"]
    facts(p, [f"2≤{n}*{b} ∧ {n}*{b}≤62"])
    if r["geometry"]:
        m = r["geometry"]["sides"]
        facts(p, [f"{n}*{b}=2*{m}", f"3≤{m} ∧ {m}%2=1"])
        for z in r["masks"]:
            x, y = z["counts"]
            facts(p, [f"{sum(z['correlations'])}=2*{x}*{y}"])
            if z["rotation"] > 1:
                j = z["rotation"]
                facts(p, [f"1<{j} ∧ {j} ∣ {m}"])
            elif z["status"] == "broken":
                a = next(v for v in z["mixed_product"] + z["mixed_power"] if Q(v))
                facts(p, [f"{rat(a)}≠0"])
        arithmetic(p, m, r["root"])
        sign(p, m, r)
    return (
        "-- The main negative-coupling cases include the exact exponential theorem.\n"
        "-- Mask recognition, root reduction and the other sign tests are external.\n"
        "import PhysicsCAS.Polygon\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
