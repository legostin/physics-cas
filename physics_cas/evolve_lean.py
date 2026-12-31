"""Kernel arithmetic on orbit enclosures, cuts and a frozen measurement plan."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

from . import evolve
from .campaign_lean import Certificates
from .evolve_bounds import envelope, reference_matrix
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO
from .mixing_wave import Wave
from .synthesis_lean import _real

LEMMAS = tuple(
    "EvolveLaw." + k
    for k in (
        "decrease",
        "regular",
        "energy",
        "displacement",
        "tube",
        "residual",
        "potential",
        "readout",
        "moment",
        "charges",
        "contrast",
        "separation",
        "gradient",
        "pair",
        "centroid",
    )
)


def rat(x):
    return f"({x}:ℚ)"


def conjunction(checks):
    """Keep each arithmetic obligation inside its own logical scope.

    Lean parses A ∧ B ∨ C as (A ∧ B) ∨ C. A successful proof of C
    alone would therefore leave A unchecked. Keep the compact format
    for lists of numeric comparisons, including nested conjunctions.
    """
    low = ("∨", "\\/", "→", "->", "↔", "∀", "∃", "if ", "let ", "match ", "fun ")
    items = list(checks)
    if len(items) == 1:
        return items[0]
    return " ∧\n  ".join(f"({t})" if any(k in t for k in low) else t for t in items)


def claim(proof, checks):
    z = conjunction(checks)
    if z and z not in proof.checked:
        proof.claim(z, "decide +kernel")
        proof.checked.add(z)


def orbit(proof, z, *, local=None):
    r = z["orbit"]
    p = z["potential"]
    init = z["input"]
    w = Wave.load(r["reference"])
    pad = number(init["padding"])
    T = number(init["horizon"])
    s = Q(r["reference"]["tangent"])
    proof.number(f"0 < {_real(pad)}")
    bases = reference_matrix(w, r["swap"], s)
    a, b, c = p["matrix"]
    check = [
        f"0 < {rat(a[0])}",
        f"0 < {rat(p['radius_sq'])}",
        f"max ({rat(b[0])}^2) ({rat(b[1])}^2) < {rat(a[0])}*{rat(c[0])}",
    ]
    target = p["matrix"] if local is None else local
    for (lo, hi), v, d in zip(target, bases, r["mass_error"], strict=True):
        check.extend([f"{rat(hi)}-{rat(v.lo)} ≤ {rat(d)}", f"{rat(v.hi)}-{rat(lo)} ≤ {rat(d)}"])
    claim(proof, check)
    a, b, c = map(rat, r["mass_error"])
    P = rat(p["radius_sq"])

    def moment(x, y, h, n):
        return (
            "("
            + "+".join(
                f"{comb(n, i)}*{x}^{i}*{y}^{n - i}*{rat(p['moments'][i + h])}" for i in range(n + 1)
            )
            + ")"
        )

    x, y = map(rat, envelope(w, r["swap"], s, Q(0)))
    shift = f"({a}*{x}^2+2*{b}*{x}*{y}+{c}*{y}^2)"
    power = f"({moment(x, y, 0, 4)}/(12*{P}))"

    def energy(tau):
        def term(v, T):
            return f"(({rat(v[0])}^2+{rat(v[1])}^2)/{rat(T)}^2)"

        return f"{rat(tau)}^2*({term(w.p, w.slow)}+{term(w.q, w.fast)})"

    e = r["energy"]
    lo, hi = map(rat, e["range"])
    left, right = map(rat, p["budget"])
    extra = power if p["signed"] or local is not None else "0"
    claim(
        proof,
        [
            f"{lo} ≤ {energy(TAU_LO)}-{shift}-{power}",
            f"{energy(TAU_HI)}+{shift}+{extra} ≤ {hi}",
            f"{shift} ≤ {rat(e['mismatch'])}",
            f"{power} ≤ {rat(e['quartic'])}",
            {
                "inside": f"{hi} ≤ {left}",
                "outside": f"{right} < {lo}",
                "open": f"{left} < {hi} ∧ {lo} ≤ {right}",
            }[e["status"]],
        ],
    )
    x, y = map(rat, r["tube"])
    u, v = map(rat, r["force_error"])
    h, j = map(rat, r["linear_box"])
    claim(
        proof,
        [
            f"{h}+{rat(pad)} = {x}",
            f"{j}+{rat(pad)} = {y}",
            f"{a}*{x}+{b}*{y}+{moment(x, y, 1, 3)}/(6*{P}) ≤ {u}",
            f"{b}*{x}+{c}*{y}+{moment(x, y, 0, 3)}/(6*{P}) ≤ {v}",
        ],
    )
    if r["swap"]:
        u, v = v, u
    i, j = map(rat, r["rotated"])
    a, b = map(rat, r["mode_error"])
    d = rat(r["distance"])
    checks = [f"{u}+{rat(abs(s))}*{v} ≤ {i}", f"{v}+{rat(abs(s))}*{u} ≤ {j}", f"{d} = {a}+{b}"]
    for case, period, limit in ((i, w.slow, a), (j, w.fast, b)):
        checks.append(f"{case}*{rat(T)}*min ({rat(T)}/2) ({rat(period)}/{rat(TAU_LO)}) ≤ {limit}")
    if r["status"] == "bounded":
        motion = f"({x}+{y})*{d}"
        if local is not None:
            dx, dy = map(rat, r["axis_error"])
            du, dv = (dy, dx) if r["swap"] else (dx, dy)
            checks.extend([f"{a}+{rat(abs(s))}*{b} ≤ {du}", f"{b}+{rat(abs(s))}*{a} ≤ {dv}"])
            motion = f"{y}*{dx}+{x}*{dy}"
        checks.extend(
            [
                f"{d} < {rat(pad)}",
                f"{motion}+{x}*{y}*({x}^2+{y}^2)/(6*{P}) ≤ {rat(r['total_error'])}",
            ]
        )
    else:
        checks.append(f"{rat(pad)} ≤ {d}")
    claim(proof, checks)
    for row in z.get("channels", {}).values():
        if row["level"] == "fixed":
            lo, hi = map(rat, row["all_margin"])
            sign = (
                f"0 ≤ {lo}"
                if row["status"] == "possible"
                else f"{hi}<0"
                if row["status"] == "refuted"
                else f"{lo}<0 ∧ 0 ≤ {hi}"
            )
        else:
            lo, hi = map(rat, row["fit"]["required"])
            gate = rat(row["gate"])
            sign = (
                f"{hi} ≤ {gate}"
                if row["status"] == "possible"
                else f"{gate}<{lo}"
                if row["status"] == "refuted"
                else f"{lo} ≤ {gate} ∧ {gate} < {hi}"
            )
        claim(proof, [f"{lo} ≤ {hi}", sign])


def schedule(proof, z):
    r = z["plan"]
    a, b, c = map(rat, r["times"])
    proof.number(f"0 < {_real(r['spacing'])}")
    checks = [f"{b}-{a} = {rat(r['spacing'])}", f"{c}-{b} = {rat(r['spacing'])}"]
    gap = rat(r["gap"])
    if Q(r["gap"]) > 0:
        checks.extend([f"0 < {gap}", f"4*{rat(r['halfwidth_limit'])} = {gap}"])
        for (x, y), (u, v) in combinations(r["intervals"], 2):
            checks.append(f"{gap} ≤ max ({rat(x)}-{rat(v)}) ({rat(u)}-{rat(y)})")
    for i, name in enumerate(r["families"]):
        x, y = map(rat, r["intervals"][i])
        checks.append(f"{x} ≤ {y}")
        for key in z["input"]["calendar"]["families"].get(name, []):
            u, v = map(rat, r["individual"][key])
            checks.append(f"{x} ≤ {u} ∧ {v} ≤ {y}")
        if "opening" in z:
            u, v = map(rat, z["opening"]["interval"])
            checks.append(
                f"{u} ≤ {y} ∧ {x} ≤ {v}"
                if i in z["opening"]["accepted"]
                else f"{y} < {u} ∨ {v} < {x}"
            )
    claim(proof, ["(" + x + ")" for x in checks])


def certificate(report):
    z = evolve.audit(report)
    proof = Certificates()
    proof.blocks.append("set_option maxRecDepth 10000")
    if "orbit" in z:
        orbit(proof, z)
    else:
        schedule(proof, z)
    return (
        "-- Rational checks on the supplied matrix, moments, boxes and margins.\n"
        "-- Model compilation, coverage, extrema and calendar search are external.\n"
        "import PhysicsCAS.Evolve\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
