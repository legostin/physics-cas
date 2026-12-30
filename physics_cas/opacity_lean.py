"""Attach a quantified continuum proof to the compiled shell and trace bounds."""

from fractions import Fraction as Q

from . import opacity
from .campaign_lean import Certificates
from .casimir_lean import facts
from .casimir_shells import check
from .evolve_lean import rat
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO
from .opacity_frames import products

LEMMAS = tuple(
    "Opacity." + x
    for x in (
        "centered",
        "response",
        "curve",
        "Trial.excess",
        "Piece.excess",
        "selectPiece",
        "certified",
        "project",
        "volume",
        "absorption",
        "monotone",
    )
) + ("SumRule.ratio",)


def total(parts):
    return "(" + " + ".join(parts) + ")"


def record(parts):
    return "⟨" + ", ".join(parts) + "⟩"


def shell(p, report, data):
    s = report["input"]
    k = data["degree"]
    a = tuple(map(Q, data["weights"]))
    n = data["sizes"]
    q, h, t, c = map(rat, (number(s["probe"]), data["reach"], data["center"], data["overlap"]))
    f = f"(4*{k}*{h}^2*{q}^2)"
    N, B, H = map(rat, (data["norm"], data["moment"], data["loss"]))
    pairs = list(enumerate(a, 1))
    z = total(f"{n[j - 1]}*(max 0 ({rat(v)}-{t}))^2" for j, v in pairs)
    facts(
        p,
        [
            f"0 < {q}",
            f"1 ≤ {h}",
            f"0 ≤ {H}",
            f"{N} = " + total(f"{n[j - 1]}*{rat(v)}" for j, v in pairs),
            f"{B} = " + total(f"{n[j - 1] * j}*{rat(v)}" for j, v in pairs),
            f"{rat(data['diagonal'])} = {z}",
        ],
    )
    facts(p, [f"0 ≤ {rat(v)} ∧ {rat(v)}*({f}+{j}) ≤ {H}*{f}" for j, v in pairs])
    best = {}
    slope = Q(data["slope"])
    for b, _, u, v, w in products(report["axes"], s["max_degree"])[k]:
        best[b] = max(best.get(b, 0), u + v * slope + w * slope**2)
    for start in range(0, 4 * k, 16):
        facts(
            p,
            [
                f"{rat(m)}*({f}+{b}) ≤ {c}*{f}"
                for b, m in sorted(best.items())
                if start < b <= start + 16
            ],
        )


def compile_trial(p, report, w):
    shell(p, report, w)
    s = report["input"]
    a, b, g = map(Q, (w["active"], w["max_trace"], w["gap"]))
    D = number(s["direct"])
    r = Q(report["mass_sq_ratio"])
    stiff = number(s["stiffness"])
    S = 4 * r * w["degree"] * Q(w["reach"]) ** 2
    cost = stiff * r * Q(w["moment"])
    z = Q(w["diagonal"]) + D * Q(w["overlap"])
    facts(
        p,
        [
            f"{rat(a)} = {rat(w['norm'])}-{rat(D)}*{rat(w['loss'])}",
            f"{rat(cost)} = {rat(stiff)}*{rat(r)}*{rat(w['moment'])}",
            f"{rat(S)} = 4*{rat(r)}*{w['degree']}*{rat(w['reach'])}^2",
            f"{rat(z)} = {rat(w['diagonal'])}+{rat(D)}*{rat(w['overlap'])}",
            f"{rat(g)} = {rat(a)}-{rat(b)}",
        ],
    )
    return record(map(rat, (a, cost, S, w["center"], z, b)))


def domain(p, r, row):
    s = r["input"]
    E = row["envelope"]
    n = row["dimension"]
    g = rat(r["gravity"])
    M = rat(row["momentum_ev"])
    h = rat(Q("6.62607015e-34"))
    J = rat(Q("1.602176634e-19"))
    A, x, z, y = map(rat, [E[k] for k in ("constant", "start", "stop", "cap")])
    m, minimum, floor = map(number, (s["electron_ev"][1], s["gravity_floor"], s["momentum_floor"]))
    facts(
        p,
        [
            f"0 < {g}",
            f"0 < {A}",
            f"{A}*4*{g}*{J}^2*{rat(TAU_HI)}^{n + 2} ≤ {h}*299792458^5",
            f"{M}^2 ≤ {A}*{z}^{n + 2}",
            f"0 < {x}",
            f"{x} ≤ {z}",
            f"1 ≤ {y}*{rat(minimum)}^2 ∨ (0 < {rat(floor)} ∧ {x}^2 ≤ {y}*{rat(floor)}^2)",
            f"{x} = {z} ∨ {rat(m)}^2 ≤ {A}*{y}*{x}^{n}",
        ],
    )
    out = row["search"]
    if not out["fraction"]:
        check(not out["pieces"] and row["status"] == "open")
        return
    e = Q(out["fraction"])
    T = rat(r["ratio_limit"])
    if row["status"] == "excess":
        facts(p, [f"{rat(e)} ≤ {rat(number(s['fraction']))}"])
    witnesses = {k: compile_trial(p, r, v) for k, v in out["witnesses"].items()}
    parts = []
    for section in out["pieces"]:
        (l, a), (u, b) = section["endpoints"]
        parts.append(record([rat(l), rat(u), rat(a), rat(b), witnesses[str(section["trial"])]]))
    name = f"pieces{n}"
    p.blocks.append(f"def {name} : List Opacity.Piece := [\n  " + ",\n  ".join(parts) + "\n]")
    p.claim(
        f"Opacity.Covers {n} {x} {z} ({y}*{x}^{n}) ({rat(e)}^2) {T} {name}",
        "apply Opacity.certified\n  · intro h\n    cases h\n  · decide +kernel\n  · decide +kernel",
    )


def uniform(p, r, row):
    v = row["flat"]
    if not v or "crossing" not in v:
        return
    n = row["dimension"]
    M = Q(row["momentum_ev"])
    s = r["input"]
    m = number(s["electron_ev"][1])
    unit = number(s["stiffness"]) * M**2
    h = Q("6.62607015e-34") * 299792458**5
    lo, hi = map(rat, v["gravity_ev"])
    a, b = map(rat, v["crossing"])
    x, y = map(Q, v["z"])
    u, w = map(rat, v["ratio"])
    C = 4 * Q(r["gravity"]) * Q("1.602176634e-19") ** 2
    t = rat(r["ratio_limit"])
    facts(
        p,
        [
            f"0 < {lo}",
            f"{lo}^{n + 2}*{rat(C)}*{rat(TAU_HI)}^{n + 2} ≤ {rat(h)}*{rat(M)}^{n}",
            f"{rat(h)}*{rat(M)}^{n} ≤ {hi}^{n + 2}*{rat(C)}*{rat(TAU_LO)}^{n + 2}",
            f"{rat(m)}*{rat(number(s['gravity_floor']))} ≤ {lo}",
            f"{rat(m)}*{rat(number(s['momentum_floor']))} ≤ {rat(M)}",
            f"{a}^2*{hi}^2 ≤ 4*{rat(m * m + x * unit)}",
            f"4*{rat(m * m + y * unit)} ≤ {b}^2*{lo}^2",
            f"{u} ≤ {t} ∧ {t} < {w}",
        ],
    )
    if v["status"] == "quiet":
        facts(p, [f"{rat(number(s['fraction']))} ≤ {a}"])
    if v["status"] == "loud":
        facts(p, [f"{b} ≤ {rat(number(s['fraction']))}"])
    for edge, key, op, answer in [(x, "upper_terms", "≥", u), (y, "lower_terms", "≤", w)]:
        terms = v[key]
        z = rat(m * m + unit * edge)
        facts(
            p,
            [
                f"{int(edge)} ≤ {rat(edge)} ∧ {rat(edge)} < {int(edge) + 1}",
                f"{z} = {rat(m)}^2+{rat(unit)}*{rat(edge)}",
                f"{rat(unit)} = {rat(number(s['stiffness']))}*{rat(M)}^2",
                f"{answer} = " + total([f"{size}*{rat(f)}" for _, size, f in terms] or ["0"]),
            ],
        )
        conditions = []
        for k, _, v0 in terms:
            c = rat(m * m + unit * k)
            conditions.append(
                f"0 ≤ {rat(v0)} ∧ {c}={rat(m)}^2+{rat(unit)}*{k} ∧ 4*{rat(v0)}^2*{z}^3 {op} ({z}-{c})*(2*{z}+{c})^2"
            )
        for j in range(0, len(conditions), 8):
            facts(p, conditions[j : j + 8])


def certificate(report):
    r = opacity.audit(report)
    s = r["input"]
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 8000000\nset_option maxRecDepth 24000")
    facts(
        p,
        [
            f"0 ≤ {rat(number(s['direct']))}",
            f"0 < {rat(number(s['stiffness']))}",
            f"1 ≤ {rat(r['mass_sq_ratio'])}",
            f"{rat(r['ratio_limit'])}=3*{rat(number(s['inverse_alpha']))}*{rat(number(s['absorption']))}",
        ],
    )
    for row in r["rows"]:
        domain(p, r, row)
        uniform(p, r, row)
    return (
        "-- Continuous proof under the response hypotheses for the compiled frames.\n"
        "-- Geometry reduction, shell enumeration and field theory are external.\n"
        "import PhysicsCAS.Opacity\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
