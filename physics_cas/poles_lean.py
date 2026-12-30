"""Exact arithmetic for selected positive-residue bounds."""

from fractions import Fraction as Q

from . import poles
from .campaign_lean import Certificates
from .casimir_lean import facts
from .casimir_shells import PI
from .evolve_lean import rat

LEMMAS = tuple(
    "PoleLaw." + s
    for s in (
        "radius",
        "shell",
        "vertex",
        "velocity",
        "coherent",
        "ceiling",
        "layer",
        "arctanFloor",
        "bin",
        "span",
        "unitarity",
        "average",
        "positiveSum",
        "excess",
        "reflect",
        "fourier",
        "rms",
        "spread",
    )
)


def witness(p, z, r, w):
    eta = rat(w["bin"])
    E = w["energy_ev"]
    l, h = map(rat, r["kk_ev"])
    a, b = map(rat, w["inner"])
    c, d = map(rat, w["outer"])
    mass, scale = map(rat, z["planck_sq_ev"])
    facts(
        p,
        [
            f"0 < {eta}",
            f"{eta}<1",
            f"{a}*{l} = {eta}*{E}",
            f"{b}*{h} = {E}",
            f"{c}*{h} = {eta}*{E}",
            f"{d}*{l} = {E}",
            f"{rat(w['gauge_radius'])} = {rat(w['layers'][-1][0])}*{eta}*{b}",
        ],
    )
    last = 0
    pieces = []
    for x, n, y in w["layers"]:
        alpha = rat(x)
        speed = rat(y)
        facts(
            p,
            [
                f"0 ≤ {alpha}",
                f"2*{alpha} < 1",
                f"0 ≤ {speed}",
                f"{speed}^2 + 4*{alpha}^2 ≤ 1",
                f"{rat(last)} ≤ {n}",
            ],
        )
        pieces.append(f"({n}-{rat(last)})*{speed}")
        last = n
    eff, I, C = map(rat, (w["effective"], w["average"], w["area"]))
    k = w["poles"]
    width = Q(z["input"]["width"])
    if width:
        t = rat((1 - Q(w["bin"]) ** 2) / width)
        facts(
            p,
            [
                f"0 < {t}",
                f"{t}*{rat(width)}=1-{eta}^2",
                f"{C}*{rat(PI.hi)} ≤ max ({t}/(1+{t}^2)) ({rat(PI.lo)}/2-1/{t})",
            ],
        )
    else:
        facts(
            p,
            [
                f"{C}=1",
                f"{rat(w['single_ceiling'])}*80*{mass}*(1-{eta}^2) = {rat(w['pole_ceiling'])}*{E}^2",
            ],
        )
    facts(
        p,
        [
            f"0 < {C}",
            f"{eff} = " + "+".join(pieces),
            f"0 < {eff}",
            f"{I}*160*{scale}*(1-{eta}^2) = {eff}*{k}*{C}*{eta}^4*{E}^2",
        ],
    )
    if w["shape"]:
        q = w["shape"]
        u = rat(q["overlap_max"])
        length = rat(q["spread_min_fm"])
        hc = rat(z["hbar_c_ev_fm"][0])
        facts(
            p,
            [
                f"1 < {I}",
                f"1 ≤ {I}*{rat(q['power_max'])}",
                f"0 < {u}",
                f"{u} < 1",
                f"1 ≤ {I}*{u}^2",
                f"0 ≤ {length}",
                f"({length}*{E})^2 ≤ 2*{r['transverse']}*(1-{u})*{hc}^2",
            ],
        )


def certificate(report):
    z = poles.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 5000000\nset_option maxRecDepth 12000")
    if "origin" in z:
        v = z["origin"]
        gap = rat(v["contrast"])
        for t in v["skip"]:
            facts(p, [f"2*{rat(t['amplitude'])} < {gap}"])
        m = z["input"]["source"]["source"]["momentum_ev"]
    else:
        m = z["input"]["geometry"]["momentum_ev"]
    mass, scale = map(rat, z["planck_sq_ev"])
    facts(p, [f"0 < {mass}", f"{mass} ≤ {scale}", f"0 < {rat(z['hbar_c_ev_fm'][0])}"])
    for r in z["rows"]:
        l, h = map(rat, r["kk_ev"])
        d = rat(r["delta"])
        facts(p, [f"0 < {l}", f"{l} ≤ {rat(m[0])}*(1-{d})", f"{rat(m[1])} ≤ {h}*(1-{d})", f"{d}<1"])
        if "origin" in z:
            for t in v["cases"]:
                if t["dimension"] == r["dimension"]:
                    facts(p, [f"{rat(x)} ≤ {d}" for x in t["logs"]])
        if r["continuous"]:
            c = r["continuous"]
            u = rat(c["upper"])
            facts(
                p,
                [
                    f"{u} ≤ 1",
                    f"{u}*80*{mass}*(1-{rat(c['max_bin'])}^2) = {rat(c['poles_max'])}*{c['pairs_max']}*{c['energy_ev']}^2",
                ],
            )
        for y in r["search"]:
            if "witness" in y:
                witness(p, z, r, y["witness"])
                facts(
                    p,
                    [
                        f"1 < {rat(y['lower'])}",
                        f"{rat(y['lower'])} = {rat(y['retention'])}*{rat(y['witness']['average'])}",
                        f"{rat(y['previous'])} ≤ 1",
                    ],
                )
            else:
                facts(p, [f"{rat(y['last'])} ≤ 1"])
        for w in r["tests"]:
            if w["energy_ev"] in (60000000, 100000000, 120000000, 150000000) or w is r["tests"][-1]:
                witness(p, z, r, w)
    return (
        "-- Checks the arithmetic on compiled counts and selected bins.\n"
        "-- Lattice enumeration, energy search and the scattering ansatz are external.\n"
        "import PhysicsCAS.Poles\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
