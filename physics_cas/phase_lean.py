"""Each complete frequency/phase tree and its amplitude conflicts in Lean."""

from . import phase
from .campaign_lean import Certificates
from .casimir_lean import facts
from .casimir_shells import check
from .evolve_lean import rat
from .mixing_cover import TAU_HI, TAU_LO
from .phase_cover import divide

LEMMAS = (
    "ExposureLaw.chord",
    "ExposureLaw.taylor",
    "VirialLaw.clockHessian",
    "DriftLaw.curvature",
    "DriftLaw.energyScale",
    "DriftLaw.cubicScale",
    "PendulumLaw.balanced",
    "DriftLaw.recenter",
) + tuple(
    "PhaseLaw." + name
    for name in (
        "tube",
        "tune",
        "mix",
        "project",
        "readout",
        "signs",
        "caps",
        "single",
        "conflict",
        "Cut.reject",
        "cover",
    )
)


def leaf(values, unit):
    # The Lean variable is the real amplitude times its cap's denominator.
    check(1 <= len(values) <= 2)
    kind = "one" if len(values) == 1 else "two"
    numbers = " ".join(f"({d * unit}) ({c})" for d, c, _, _ in values)
    return f"(.done (.{kind} {numbers}))"


def sweep(p, test, pivot):
    band = phase.parse_band(test["band"])
    B = band.limit
    n = B.numerator
    unit = B.denominator
    cells = test["cells"]
    if test["status"] != "excluded":
        # An incomplete tree makes no claim about its unvisited leaves.
        for j in range(0, len(cells), 48):
            data = ",\n  ".join(leaf(t, unit) for _, t in cells[j : j + 48])
            p.claim(
                f"([{data}] : List PhaseLaw.Tree).all (PhaseLaw.Tree.ok {n}) = true",
                "decide +kernel",
            )
        return
    pos = 0

    def build(path, box):
        nonlocal pos
        check(pos < len(cells))
        address, entry = cells[pos]
        check(address.startswith(path) and len(path) <= 48)
        if path == address:
            pos += 1
            return leaf(entry, unit)
        a, b = divide(box, pivot)
        name = "frequency" if a[1] != b[1] else "phase"
        left = build(path + "0", a)
        right = build(path + "1", b)
        return f"(.{name} {left}\n   {right})"

    tree = build("", band.domain())
    check(pos == len(cells))
    p.claim(f"PhaseLaw.Tree.ok {n} {tree} = true", "decide +kernel")


def pair(p, q, rows):
    i, j = q["indices"]
    u, v = rows[i], rows[j]
    l = u.t - v.t - u.width - v.width
    h = u.t - v.t + u.width + v.width
    check(u.side == 1 and v.side == -1)
    b, d, jump, A, m = map(rat, (q["slope"], q["duration"], q["jump"], q["amplitude"], q["margin"]))
    facts(
        p,
        [
            f"0 < {rat(l)}",
            f"{b}*{rat(l)} ≤ {b}*{d}",
            f"{b}*{rat(h)} ≤ {b}*{d}",
            f"0 < {m}",
            f"{m} ≤ {rat(u.y)}-{rat(v.y)}-{jump}-2*{A}-{b}*{d}",
        ],
    )


def tube(p, c):
    a, u, q, b = map(rat, (c["mu"], c["square"], c["q"], c["balance"]))
    facts(
        p,
        [
            f"0 < {q}",
            f"{q} ≤ 1",
            f"0 < {a}",
            f"{a} ≤ 1-{q}/10",
            f"{q} ≤ {u}*{a}",
            f"0 < {b}",
            f"{b} ≤ 1-{u}/8",
        ],
    )


def physical(p, r, rows):
    S = rat(r["signal"])
    for t in r["cases"]:
        if "global" not in t:
            continue
        m = t["frequency"]
        e, K, a = map(rat, (t["energy"], t["strength"][0], t["original"][0]))
        c = t["global"]
        tube(p, c)
        A, b, w, q = map(rat, (c["amplitude"], c["balance"], c["fourth"], c["q"]))
        l, h = map(rat, c["period"])
        facts(
            p,
            [
                f"{rat(t['slow']['q'])} ≤ {q}",
                f"{rat(t['fast']['q'])} ≤ {q}",
                f"{S}*{e} ≤ {A}^2*{K}*{a}*{m}^2*{b}",
                f"{w}*{S}*{q} ≤ {m}^4*{K}*{a}*{e}*{b}^2",
                f"{rat(TAU_HI)}^4 ≤ {w}*{h}^4",
                (
                    f"{l}^2*{rat(t['strength'][1])}*{rat(t['original'][1])}*"
                    f"{m}^2*{rat(t['cap'])}^2 ≤ {rat(TAU_LO)}^2"
                ),
            ],
        )
        for k in ("constraint", "high", "far"):
            if k in t:
                pair(p, t[k], rows)
        if t.get("method") == "contrast":
            g = rat(r["contrast"])
            facts(p, [f"2*{A} < {g}", f"2*{rat(t['high_amplitude'])} < {g}"])
    for group in r["envelopes"]:
        v = group["band"]
        for c in group["entries"]:
            t = r["cases"][c["index"]]
            m = t["frequency"]
            e, K, a = map(rat, (t["energy"], t["strength"][0], t["original"][0]))
            tube(p, c)
            A, b, u, q, mu, C = map(
                rat, (c["amplitude"], c["balance"], c["square"], c["q"], c["mu"], c["cubic"])
            )
            D, X, M, T = map(rat, (c["drive"], c["casimir"], c["matter"], c["rest"]))
            facts(
                p,
                [
                    f"{S}*{e} ≤ {A}^2*{K}*{a}*{m}^2*{b}",
                    f"{A} ≤ {rat(v['amplitude'])}",
                    f"{A}*{u} ≤ 6*{m}^2*{rat(v['error'])}",
                    f"{m}^2*{e}^2*{q}*(1/24+{u}/120)^2 ≤ {C}^2*{mu}^3",
                    f"{e}/2+{X}+{M}+{T}+{C} ≤ {D}",
                    f"{D} ≤ {rat(v['drive'])}",
                ],
            )


def certificate(report):
    z = phase.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 24000\nset_option maxHeartbeats 8000000")
    rows, slopes, jump, pivot, _ = phase.setup(z["input"])
    facts(p, [f"{rat(slopes[0])} < {rat(slopes[1])}", f"0 ≤ {rat(jump)}"])
    if "far" in z:
        pair(p, z["far"], rows)
    if "reduction" in z:
        physical(p, z["reduction"], rows)
    for test in z.get("tests", []):
        sweep(p, test, pivot)
    return (
        "-- Kernel checks the compiled trees and amplitude cuts.\n"
        "-- Row coefficients, observation windows and physical input are external.\n"
        "import PhysicsCAS.Phase\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
