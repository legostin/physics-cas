"""Small exact certificates for phase relations, mass bounds and initial bending."""

from fractions import Fraction as Q

from . import valley
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = tuple(
    "ValleyLaw." + s
    for s in (
        "cubic",
        "cancel",
        "translate",
        "generate",
        "obstruction",
        "split",
        "parity",
        "diagonal",
        "kernel",
        "gap",
        "bend",
        "contrast",
        "tangent",
    )
)


def expr(terms):
    return "(" + ("+".join(terms) or "(0:ℚ)") + ")"


def dot(a, b):
    return expr(f"{rat(x)}*{rat(y)}" for x, y in zip(a, b, strict=True) if Q(x) and Q(y))


def inner(a, b, R):
    return expr(f"{rat(x)}*{rat(y)}/{rat(z)}" for x, y, z in zip(a, b, R, strict=True) if x and y)


def relations(p, c):
    w = c["frequencies"]
    for row in c["relations"]:
        facts(p, [f"{dot(row, t)}=0" for t in zip(*w, strict=True)])
    for step in c["steps"]:
        if "witness" not in step:
            continue
        t = step["witness"]
        x = t["turns"]
        h = t["long"]
        facts(p, [f"{dot(h, col)}=0" for col in zip(*w, strict=True)])
        for row in c["relations"][: step["count"]] + [h]:
            phase = sum(y * Q(z) for y, z in zip(row, x, strict=True))
            facts(p, [f"{dot(row, x)}={rat(phase // 1)}+{rat(t['angle'] if row == h else 0)}"])
        a = rat(t["angle"])
        facts(p, [f"0<{a} ∧ {a}<1"])


def mass(p, z):
    R = z["radii_sq"]
    rows = z["binomials"]
    g = z["spectrum"]
    facts(p, [f"0<{rat(y)}" for y in R])
    for lock in rows:
        u, v, k, d = (lock[y] for y in ("first", "second", "frequency", "radial"))
        b, t = map(rat, (lock["weight"], lock["radial_norm_sq"]))
        facts(
            p,
            [
                f"{rat(x)}-{rat(y)}={rat(a)} ∧ |{rat(x)}|-|{rat(y)}|={rat(c)}"
                for x, y, a, c in zip(u, v, k, d, strict=True)
            ],
        )
        facts(p, [f"0<{b} ∧ {b}*{inner(k, k, R)}=1", f"{b}*{inner(d, d, R)}={t} ∧ {t}≤1"])
    lo, hi = map(rat, g["normal"])
    facts(p, [f"0<{lo} ∧ {lo}≤1 ∧ 1≤{hi}"])
    chosen = [rows[k] for k in g["basis"]]
    for i, a in enumerate(chosen):
        for j, b in enumerate(chosen):
            v = inner(a["frequency"], b["frequency"], R)
            f = rat(g["gram"][i][j])
            col = [q[j] for q in g["inverse"]]
            facts(p, [f"{rat(a['weight'])}*{v}={f}", f"{dot(g['gram'][i], col)}={int(i == j)}"])
            if "eigenvalues" in g:
                facts(p, [f"{f}={int(i == j)}"])
                if i != j:
                    facts(p, [f"{inner(a['radial'], b['radial'], R)}=0"])
        bound = expr(f"|{rat(x)}|" for x in g["inverse"][i])
        facts(p, [f"{lo}*{bound}≤1"])
    diagonal = [rat(t["radial_norm_sq"]) for t in rows]
    if "eigenvalues" in g:
        facts(p, [f"1+{a}≤{hi}" for a in diagonal])
        facts(p, [f"{lo}≤{rat(x['value'])} ∧ {rat(x['value'])}≤{hi}" for x in g["eigenvalues"]])
    else:
        facts(p, [f"1+{expr(diagonal)}≤{hi} ∧ {len(rows)}≤{hi}"])


def curve(p, c, z, s):
    w = c["frequencies"]
    R = z["radii_sq"]
    m = z["metric"]
    d = s["direction"]
    for i, a in enumerate(zip(*w, strict=True)):
        for j, b in enumerate(zip(*w, strict=True)):
            t = expr(
                f"{rat(x)}*{rat(y)}*{rat(h)}" for x, y, h in zip(a, b, R, strict=True) if x and y
            )
            facts(p, [f"{t}={rat(m[i][j])}"])
    data = z["curve"]
    for k, y in zip(w, data["rates"], strict=True):
        facts(p, [f"{dot(k, d)}={rat(y)}"])
    speed, bend, lead, floor = [rat(data[k]) for k in ("speed_sq", "bend_sq", "leading", "floor")]
    for deg, x in ((2, speed), (4, bend)):
        lhs = expr(f"{rat(a)}*{rat(r)}^{deg}" for a, r in zip(R, data["rates"], strict=True))
        facts(p, [f"{lhs}={x}"])
    for a, b in zip(z["binomials"], data["extra"], strict=True):
        x = expr(
            f"{rat(v)}*{rat(t)}^2" for v, t in zip(a["radial"], data["rates"], strict=True) if v
        )
        facts(p, [f"{rat(a['weight'])}*{x}^2={rat(b)}"])
    facts(
        p,
        [
            f"{speed}^2=8*{floor}*{expr(map(rat, R))}",
            f"{bend}+{expr(map(rat, data['extra']))}=8*{lead}",
            f"0<{floor} ∧ {floor}≤{lead}",
        ],
    )


def certificate(report):
    r = valley.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 16000000\nset_option maxRecDepth 24000")
    s = r["input"]
    facts(p, [f"4≤{s['degree']} ∧ {s['degree']}%2=0"])
    for t in r.get("forms", [r]):
        c, z = t["classification"], t["well"]
        facts(p, [f"{z['zero']}+{z['massive']}={z['dimension']}"])
        relations(p, c)
        mass(p, z)
        curve(p, c, z, s)
    for entry in r.get("samples", []):
        q = entry["swaps"]
        facts(p, [f"{q['extra_floor']}+2={len(q['pairs'])} ∧ 0<{q['extra_floor']}"])
    return (
        "-- Enumeration, the coordinate map, Smith factors and spectral reduction are external.\n"
        "-- Check the relations, lost angles, Gram identities and quartic departure coefficient.\n"
        "import PhysicsCAS.Valley\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
