"""Arithmetic checks on a frequency bracket, an energy budget and a signal tube."""

from fractions import Fraction as Q

from . import pendulum
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat
from .mixing_wave import norm2
from .pendulum_model import prepare

LEMMAS = (
    "EvolveLaw.displacement",
    "EvolveLaw.tube",
    "EvolveLaw.residual",
    "EvolveLaw.potential",
    "EvolveLaw.centroid",
    "VirialLaw.noExit",
) + tuple(
    "PendulumLaw." + k
    for k in (
        "tuning",
        "chebyshev",
        "cubic",
        "fifth",
        "balanced",
        "linearized",
        "rotate",
        "slow",
        "sensitivity",
        "radius",
        "product",
        "interpolate",
        "excess",
        "cap",
        "conflict",
    )
)


def bracket(p, r, S):
    x, y = map(rat, r["scale"])
    a, b = map(rat, r["radius"])
    l, h = map(rat, r["coefficient"])
    u, v = map(rat, r["omega"])
    z, c = map(rat, (r["shift"], r["center"]))
    facts(
        p,
        [
            f"0 < {l}",
            f"{z} < {x}^2",
            f"{x} ≤ {y}",
            f"0 < {u}",
            f"0 < {a}",
            f"{h}*({x}^2-{z}) ≤ {u}^2",
            f"{v}^2 ≤ {l}*({y}^2-{z})",
            f"{a}^2 ≤ {S}*{x}^2",
            f"{S}*{y}^2 ≤ {b}^2",
            f"{a} ≤ {c}",
            f"{c} ≤ {b}",
        ],
    )


def trajectory(p, o, t, cal):
    S = rat(t.clock.signal)
    m = cal["matched"]
    for r in (cal["coarse"], m):
        bracket(p, r, S)
    l, h = map(rat, m["scale"])
    lo, hi = map(rat, cal["coarse"]["scale"])
    a, b = map(rat, m["radius"])
    u, v = map(rat, m["omega"])
    f = cal["forces"]
    facts(p, [f"{lo} ≤ {l}", f"{h} ≤ {hi}", *(f"0 < {rat(x)}" for x in f["well"])])
    A, B, K, r, F, d, e, E, g, w = (
        rat(o[k])
        for k in (
            "amplitude",
            "tube",
            "linear_sq",
            "residual",
            "force",
            "fast_error",
            "slow_error",
            "energy",
            "phase_energy",
            "budget",
        )
    )
    z = rat(m["shift"])
    T = rat(t.horizon)
    pad = rat(t.padding)
    m0 = m["frequency"]
    x, y = map(rat, t.wave.amplitude)
    s = f"({x}^2+{y}^2)"
    tail = rat(f["tail"])
    vs = rat(t.wave.slow[1])
    facts(
        p,
        [
            f"{s} ≤ {A}^2",
            f"0 < {A}",
            f"{A}+{pad} ≤ {B}",
            f"{v}^2 ≤ {K}*(1-{z}/{l}^2)",
            f"{K}*{x}^2+{v}^2*{y}^2+{vs}^2+{tail} ≤ {E}",
            f"{K}*{s}+{vs}^2+{tail} ≤ {g}",
        ],
    )
    c = f"({m0}/{a})"
    if t.balanced:
        facts(
            p,
            [
                f"8*{S}*{z} = {m0}^2*{s}",
                f"{K}*({c}^2*({B}^3/4+3*({B}^2-{s})*{B}/4)/6+{c}^4*{B}^5/120) ≤ {r}",
            ],
        )
    else:
        facts(p, [f"{z}=0", f"{K}*{c}^2*{B}^3/6 ≤ {r}"])
    facts(
        p,
        [
            f"{r}+{rat(f['fast'])} ≤ {F}",
            f"{F}*{T}*min ({T}/2) (1/{u}) ≤ {d}",
            f"{rat(f['slow'])}*{T}^2/2 ≤ {e}",
        ],
    )
    if o["status"] != "bounded":
        facts(p, [f"{pad} ≤ {d}" if o["by"] == "padding" else f"{w} < {E}"])
        return
    j, k, q, sig, maxsig = (
        rat(o[v])
        for v in ("fast_signal", "slow_signal", "scale_error", "total_error", "max_signal")
    )
    Y = rat(abs(t.wave.slow[0]) + t.horizon * abs(t.wave.slow[1]))
    R = rat(m["center"])
    facts(
        p,
        [
            f"{d} < {pad}",
            f"{E} ≤ {w}",
            f"{Y}+{e} ≤ {rat(o['tube_slow'])}",
            f"max ({R}-{a}) ({b}-{R})*min (({Y}/{a})^3/3) (1+{Y}/{a}) ≤ {q}",
            f"min {b} ({Y}+{e})*({d}+{B}^3/(6*{a}^2)) ≤ {j}",
            f"{A}*({e}+{q}) ≤ {k}",
            f"{j}+{k} ≤ {sig}",
            f"{A}*{R}+{sig} ≤ {maxsig}",
        ],
    )
    if Q(o["phase_energy"]) <= Q(o["budget"]):
        facts(p, [f"{g} ≤ {w}"])


def certificate(report):
    z = pendulum.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 16000")
    t = prepare(z["input"])
    n = z["dimension"]
    facts(p, [f"0 < {rat(t.clock.energy)}", f"0 < {rat(norm2(t.wave.amplitude))}"])
    if z["input"]["multiplicity"] == "graviton":
        facts(p, [f"2*{rat(t.count)} = ({n}+4)*({n}+1)"])
    if "orbit" in z:
        trajectory(p, z["orbit"], t, z["calibration"])
    if "probe" in z:
        w = z["probe"]
        a, b = map(rat, w["offset"])
        l, h = map(rat, w["outer"])
        facts(p, [f"{l} ≤ {a}", f"{b} ≤ {h}"])
        if w["status"] == "possible":
            facts(p, [f"{a} ≤ {b}"])
        if w["status"] == "miss":
            facts(p, [f"{h} < {l}"])
    for _, receiver in sorted(z.get("channels", {}).items()):
        for r in receiver["endpoints"]:
            if r["level"] == "free" and r["status"] == "possible":
                facts(p, [f"{rat(r['fit']['required'][1])} ≤ {rat(r['gate'])}"])
                base = r["constant"]["required"][0]
                gap = r["fit"]["gates"][base]["outer"]
                if Q(gap["gap"]) > 0:
                    l, h = map(rat, gap["offset"])
                    facts(p, [f"{h} < {l}"])
    return (
        "-- Algebraic tuning, tube and readout bounds where available.\n"
        "-- The potential, spectral estimates, source and time subdivision remain external.\n"
        "import PhysicsCAS.Pendulum\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
