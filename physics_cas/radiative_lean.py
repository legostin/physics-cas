"""Checks of the metric, finite moment tests and final curvature comparisons."""

from fractions import Fraction as Q
from itertools import product

from . import radiative
from .campaign_lean import Certificates
from .casimir_bounds import MAX_DEGREE, scale_range, volume
from .casimir_lean import direction, facts, sign
from .casimir_masses import split
from .casimir_profiles import Block, powers, traces
from .casimir_shells import prefactor, spectrum
from .evolve_lean import rat
from .radiative_matrix import FIELD

LEMMAS = ("VacuumLaw.screen", "CasimirLaw.passes") + tuple(
    "RadiativeLaw." + k
    for k in (
        "elementary",
        "symmetric",
        "metric",
        "determinant",
        "difference",
        "axes",
        "mixedBound",
        "hierarchy",
        "near",
        "stationary",
        "coset",
    )
)


def metric(p, blocks, x):
    n = blocks[0].group.order
    waves = [(u, v) for b in blocks[1:] for u, v, *_ in b.terms]
    (a, b), (c, d) = waves
    facts(p, [f"({a}:ℤ)*({c})+({b}:ℤ)*({d}) = 0"])
    for t in blocks[1:]:
        facts(p, [f"0 < {rat(t.a)} - {rat(t.b)}*{rat(x.hi)}", f"8*{rat(t.b)}={n}*{rat(t.a)}"])
        for u, v, _, _, w in t.terms:
            facts(p, [f"{t.group.order}*{rat(t.a)}*{rat(w)}^2*({rat(u)}^2+{rat(v)}^2)=2"])


def moments(p, blocks, vector):
    u, v = map(rat, vector[:2])
    x, y = map(rat, vector[-2:])
    for b in blocks:
        for _, a, t, c in powers(b, MAX_DEGREE)[: b.group.order]:
            if a or t or c:
                facts(p, [f"{rat(a)}*{u}*{x}+{rat(t)}*({u}*{y}+{v}*{x})+{rat(c)}*{v}*{y} = 0"])


def determinant(p, row, lam):
    primary = row.get("adapted", row["total"])
    det = primary["determinant"]
    (i, x), (j, y), (k, z) = map(split, primary["entries"])
    o = primary["det_order"]
    lhs, rhs = i + k - o, 2 * j - o
    h, g = y.absolute().power(2) * lam.power(rhs), x * z * lam.power(lhs)
    l, u = map(rat, det)
    # Cover both signs of the diagonal product, all corners and the
    # square at the extrema of |mixed|, including a possible interior zero.
    for a, c, e in product(
        dict.fromkeys(x.record()), dict.fromkeys(z.record()), dict.fromkeys(lam.power(lhs).record())
    ):
        v = f"{rat(a)}*{rat(c)}*{rat(e)}"
        facts(p, [f"{rat(g.lo)} ≤ {v}", f"{v} ≤ {rat(g.hi)}"])
    for a, e in product(
        dict.fromkeys(y.absolute().record()), dict.fromkeys(lam.power(rhs).record())
    ):
        v = f"{rat(a)}^2*{rat(e)}"
        facts(p, [f"{rat(h.lo)} ≤ {v}", f"{v} ≤ {rat(h.hi)}"])
    facts(p, [f"{l} ≤ {rat(g.lo)}-{rat(h.hi)}", f"{rat(g.hi)}-{rat(h.lo)} ≤ {u}"])
    (a, b), (c, d) = row["basis"]
    z = (a * d - b * c) ** 2
    a, c = map(rat, row["total"]["determinant"])
    facts(p, [f"0 < ({z}:ℕ)", f"{a}*{z} ≤ 4*{l}", f"4*{u} ≤ {c}*{z}"])
    sign(p, primary["status"], det, [t["curvature"] for t in primary["entries"]])


def verdict(p, clock):
    if clock["test"] == "clock":
        facts(p, [f"0 < {rat(clock['excess'][0])}"])
    if clock["test"] == "passes":
        if "diagonal" in clock:
            a, c = map(rat, clock["diagonal"])
            facts(p, [f"4*{rat(clock['demand'])}^2*{c} ≤ {a}"])
        else:
            facts(p, [f"{rat(clock['excess'][1])} ≤ 0"])


def phases(p, data):
    if not data["complete"]:
        return
    (a, b), (c, d) = data["basis"]
    facts(p, [f"(({a}:ℤ)*({d})-({b})*({c}))^2 = {data['index']}^2"])
    u, v = map(rat, data["strength"])
    (a, b), (c, d) = [list(map(rat, es)) for es in data["errors"]]
    facts(p, [f"0 ≤ {b}", f"{a}<{u}", f"{d}<{v}", f"{b}*{c} < ({u}-{a})*({v}-{d})"])
    for lo, hi in data["signs"]:
        facts(p, [f"{v} ≤ {rat(lo)}" if Q(lo) > 0 else f"{rat(hi)} ≤ -{v}"])


def certificate(report):
    z = radiative.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 16000")
    spec = z["input"]
    x = radiative.interval(spec["scale"]).power(2)
    lam = scale_range(x)
    facts(p, [f"0 < {rat(lam.hi)}", f"{rat(lam.lo)} ≤ {rat(lam.hi)}"])
    for data in z["stationary"]:
        phases(p, data)
    for row in z["rows"]:
        blocks = [Block.parse(b, x.hi) for b in row["blocks"]]
        metric(p, blocks, x)
        for e in row["loop"]:
            if "newton" in e:
                moments(p, blocks, e["direction"])
            elif "outer" in e:
                n = row["dimension"]
                s, tail = spectrum(n, spec["cut"])
                vol = volume(traces(blocks, x, FIELD[0], MAX_DEGREE)[0], x)
                data = {
                    "dimension": n,
                    "finite": s.record(),
                    "tail": str(tail),
                    "volume": vol.record(),
                    "prefactor": prefactor(n).record(),
                }
                direction(p, data, e, lam.hi)
        determinant(p, row, lam)
        verdict(p, row["clock"])
    return (
        "-- Metric, vanishing moments, determinant corners and final comparisons.\n"
        "-- Enumeration, trace coefficients, shell sums and interval assembly are external.\n"
        "import PhysicsCAS.Radiative\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
