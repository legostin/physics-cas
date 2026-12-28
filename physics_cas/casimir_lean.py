"""Kernel checks on the arithmetic following the spectral reduction."""

from fractions import Fraction as Q

from . import casimir
from .campaign_lean import Certificates
from .casimir_bounds import scale_range, unpack
from .casimir_shells import PI
from .evolve_lean import claim, rat

LEMMAS = ("VacuumLaw.screen",) + tuple(
    "CasimirLaw." + k
    for k in (
        "degree",
        "majorant",
        "powers",
        "shellStep",
        "shells",
        "lattice",
        "sumAngle",
        "sineNat",
        "sineInt",
        "mode",
        "index",
        "phases",
        "roots",
        "parity",
        "diagonal",
        "mixed",
        "determinant",
        "clockCap",
        "stableCap",
        "passes",
        "radius",
        "addErrors",
    )
)


def facts(p, items):
    claim(p, [v for v in items if v not in p.checked])
    p.checked.update(items)


def major(p, z, n, speed, lam):
    r, b, e, a, w = [rat(z[k]) for k in ("radius", "envelope", "exponential", "series", "bound")]
    j = z["order"]
    facts(
        p,
        [
            f"0 < {r}",
            f"4*{rat(lam)} ≤ {r}",
            f"2*{b} ≤ 1",
            f"{e} < 2",
            f"0 < {a}",
            f"1 ≤ {a}^2*(2-{e})^{n + 4}",
            f"({rat(speed)}*{j})^2*{a} ≤ {w}*{r}^{j}",
        ],
    )


def direction(p, t, z, lam):
    # All directions have the same ambient bound. Share these heavy facts.
    for k in ("outer", "inner"):
        major(p, z[k], t["dimension"], z["speed"], lam)
    k = z["last"] + 1 - z["order"]
    a, b = map(rat, z["partial"])
    x, y = map(rat, z["unscaled"])
    u, v = rat(z["lattice_error"]), rat(z["taylor_error"])
    facts(
        p,
        [
            f"{rat(t['tail'])}*{rat(z['outer']['bound'])} ≤ {u}",
            f"{rat(t['finite'][1])}*{rat(z['inner']['bound'])}*{rat(lam)}^{k} ≤ {v}",
            f"{a}-({u}+{v})={x}",
            f"{b}+({u}+{v})={y}",
        ],
    )
    l, h = map(rat, z["curvature"])
    for c in (x, y):
        for i in (0, 1):
            f = rat(t["prefactor"][i])
            w = rat(t["volume"][i])
            facts(p, [f"{l} ≤ -{c}*{w}*{f}", f"-{c}*{w}*{f} ≤ {h}"])


def sign(p, kind, det, entries):
    a, c = entries[0], entries[2]
    lo, hi = map(rat, det)
    if kind == "maximum":
        facts(p, [f"0 < {lo}", f"{rat(a[1])} < 0"])
    elif kind == "minimum":
        facts(p, [f"0 < {lo}", f"0 < {rat(a[0])}"])
    elif kind == "saddle" and Q(det[1]) < 0:
        facts(p, [f"{hi}<0"])
    elif kind in ("saddle", "negative"):
        facts(p, [f"{rat(t[1])}<0" for t in (a, c) if Q(t[1]) < 0])
        facts(p, [f"0<{rat(t[0])}" for t in (a, c) if Q(t[0]) > 0])


def loop(p, t, cut, lam):
    n = t["dimension"]
    u = rat(t["tail"])
    facts(
        p,
        [
            f"({n}:ℕ) ≤ {cut}",
            f"0 < {u}",
            f"(4*{cut}^2*{u})^2 ≥ ({n}+4)^2*(2*{rat(PI.hi)}*{rat('2.718282')}/{n})^{n}*{rat('1.000001')}^{2 * n}",
        ],
    )
    for e in t["directions"]:
        direction(p, t, e, lam)
    m = t["matrix"]
    if m["status"] in ("minimum", "maximum"):
        axis = 0 if m["status"] == "minimum" else 1
        witness = next(
            e["curvature"] for e in t["directions"] if (1 - 2 * axis) * Q(e["curvature"][axis]) > 0
        )
        sign(p, m["status"], m["determinant"], [witness, *m["entries"][1:]])
    else:
        sign(p, m["status"], m["determinant"], m["entries"])
    if m["status"] in ("saddle", "negative"):
        for e in t["directions"]:
            a, b = e["curvature"]
            if Q(b) < 0:
                facts(p, [f"{rat(b)}<0"])
            elif Q(a) > 0:
                facts(p, [f"0<{rat(a)}"])


def compare(p, z, t, spec, x):
    count = spec["count"]
    tot = z["total"]
    sign(p, tot["status"], tot["determinant"], [e["curvature"] for e in tot["entries"]])
    w = z["clock"]
    if w["test"] == "clock":
        facts(p, [f"0 < {rat(w['excess'][0])}"])
    if w["test"] == "passes":
        if "diagonal" in w:
            a, c = map(rat, w["diagonal"])
            facts(p, [f"4*{rat(w['demand'])}^2*{c} ≤ {a}"])
        else:
            facts(p, [f"{rat(w['excess'][1])} ≤ 0"])
    for u in z["necessary"]:
        i = 0 if u["direction"] == [1, 1] else 2
        v = z["vacuum"][i]
        c = t["directions"][2 + i // 2]
        den = unpack(c["curvature"]).scale(-count).lo
        d = u["delta"]
        f = rat(v["curvature"][1])
        h = rat(u["upper"])
        left, right = map(rat, u["factor"])
        facts(
            p,
            [
                f"0 < {rat(den)}",
                f"{right}^4*{rat(den)} ≥ {f}",
                f"{left}^4*{rat(unpack(c['curvature']).scale(-count).hi)} ≤ {rat(v['curvature'][0])}",
            ],
        )
        if d >= 0:
            facts(p, [f"{h}^4*{rat(den)} ≥ {f}*{rat(x.hi)}^{d}"])
        else:
            facts(p, [f"{h}^4*{rat(den)}*{rat(x.lo)}^{abs(d)} ≥ {f}"])
    if "clock_cap" in z:
        b = z["clock_cap"]
        m, g, s, h, f = map(
            rat, [b[k] for k in ("margin", "gap", "radicand", "upper", "reference")]
        )
        d = b["delta"]
        facts(
            p, [f"0 < {m}", f"({m}+{g})^2 ≤ {s}", f"{f}*{rat(x.hi)}^{d} ≤ {abs(count)}*{m}*{h}^4"]
        )
    if z.get("outside"):
        facts(p, [f"{rat(z['upper'])} < {rat(Q(spec['ratio']))}"])


def certificate(report):
    z = casimir.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 16000")
    x = scale_range(unpack(z["scale_sq"]))
    cut = z["input"]["cut"]
    facts(
        p,
        [
            f"0 < {rat(x.hi)}",
            f"{rat(z['scale_sq'][1])} ≤ {rat(x.hi)}^2",
            f"0 ≤ {rat(x.lo)}",
            f"{rat(x.lo)}^2 ≤ {rat(z['scale_sq'][0])}",
        ],
    )
    for k, row in sorted(z["branches"].items()):
        t = row["loop"]
        loop(p, t, cut, x.hi)
        if "comparison" in row:
            compare(p, row["comparison"], t, z["input"]["sector"], x)
    if "stationary" in z:
        b = z["stationary"]
        for k in ("outer", "inner"):
            major(p, b[k], t["dimension"], 1, x.hi)
        err = rat(b["error"])
        facts(p, [f"{rat(b['finite'])}+{rat(b['taylor_error'])}+{rat(b['lattice_error'])}={err}"])
        if b["complete"]:
            facts(p, [f"{err} < 5*{rat(b['leading'])}"])
        if "upper" in b:
            facts(
                p,
                [
                    f"{rat(d['comparison']['upper'])} ≤ {rat(b['upper'])}"
                    for d in z["branches"].values()
                ],
            )
    return (
        "-- Rational comparisons on the compiled shells, majorants and mass tests.\n"
        "-- The spectrum, Gaussian estimate and Fourier coefficients are external inputs.\n"
        "import PhysicsCAS.Casimir\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
