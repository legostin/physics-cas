"""Lean replay of guard bounds, endpoint brackets and sparse contrasts."""

from fractions import Fraction as Q

from . import evolve_lean, segment
from .campaign_lean import Certificates
from .evolve_bounds import amplitude
from .evolve_lean import claim, rat
from .levels_models import number
from .mixing_wave import Wave
from .segment_family import difference
from .synthesis_lean import _real

LEMMAS = evolve_lean.LEMMAS + tuple(
    "SegmentLaw." + k
    for k in (
        "product",
        "chord",
        "envelope",
        "tangent",
        "transfer",
        "support",
        "minimum",
        "crossing",
        "affine",
        "bias",
        "noise",
        "separate",
        "hide",
        "second",
    )
)


def line(proof, z, *, local=None):
    source = z["input"]
    pad = source.get("padding", source["source"]["padding"])
    evolve_lean.orbit(
        proof,
        {
            "input": {"horizon": z["horizon"], "padding": pad},
            "potential": z["potential"],
            "orbit": z["guard"],
        },
        local=local,
    )
    g = z["guard"]["reference"]
    checks = []
    for endpoint in z["endpoints"]:
        for field in ("p", "q"):
            checks.extend(
                f"|{rat(x)}| ≤ {rat(y)}" for x, y in zip(endpoint[field], g[field], strict=True)
            )
    claim(proof, checks)
    w = difference(*map(Wave.load, z["endpoints"]))
    x = rat(amplitude(w.p, w.slow, Q(z["horizon"])))
    y = rat(amplitude(w.q, w.fast, Q(z["horizon"])))
    claim(
        proof,
        [f"{rat(abs(w.m))}*({x}^2+{y}^2)/2+{rat(abs(w.n))}*{x}*{y} ≤ 4*{rat(z['chord_error'])}"],
    )
    for d in z.get("channels", {}).values():
        if d["passed"]:
            for r in d["ends"]:
                if r["level"] == "fixed":
                    claim(proof, [f"0 ≤ {rat(r['all_margin'][0])}"])
                else:
                    claim(proof, [f"{rat(r['fit']['required'][1])} ≤ {rat(r['gate'])}"])


def extreme(proof, arc, sign):
    t = 0 if sign > 0 else 1
    a0, b0 = [sign * Q(p[t]) for p in arc["arc"][:2]]
    c0 = -sign * Q(arc["arc"][2][1 - t])
    a, b, c = map(rat, (a0, b0, c0))
    u = rat(arc["extrema_at"][t])
    l = rat(sign * Q(arc["interval"][t]))
    p = f"((1-{u})*{a}+{u}*{b}+{u}*(1-{u})*{c})"
    cases = [f"{l} ≤ {a}", f"{l} ≤ {b}", f"0 ≤ {u}", f"{u} ≤ 1", f"{p} = {l}"]
    if c0 >= 0:
        cases.append(f"0 ≤ {c}")
    elif b0 - a0 + c0 >= 0:
        cases.append(f"0 ≤ {b}-{a}+{c}")
    elif b0 - a0 - c0 <= 0:
        cases.append(f"{b}-{a}-{c} ≤ 0")
    else:
        cases.extend([f"{c}<0", f"{b}-{a}+{c}=2*{c}*{u}"])
    claim(proof, cases)


def total(v):
    return "(" + " + ".join(v) + ")" if v else "(0:ℚ)"


def plan(proof, z):
    p = z["plan"]
    proof.number(f"0 < {_real(p['count'])}")
    instruments = z["input"]["calendar"]["instruments"]
    obs = p["observations"]
    for k, r in instruments.items():
        group = [d for d in obs if d["instrument"] == k]
        if r["background"] != "zero":
            claim(proof, [total([rat(d["weight"]) for d in group]) + " = 0"])
        if r["background"] == "line":
            claim(proof, [total([f"{rat(d['weight'])}*{rat(d['time'])}" for d in group]) + " = 0"])
    cost = rat(p["cost"])
    terms = [
        f"{rat(abs(Q(d['weight'])))}*{rat(number(instruments[d['instrument']]['weight']))}"
        for d in obs
    ]
    claim(proof, [f"{total(terms)} = {cost}", f"{cost} ≤ 1"])
    for k, attr in zip(p["labels"], ("left", "right"), strict=True):
        item = p["contrast"][k]
        for i, pair in enumerate(item["arc"]):
            for j, value in enumerate(pair):
                row = []
                for d in obs:
                    w = Q(d["weight"])
                    x = d[attr][i][j if w >= 0 else 1 - j]
                    row.append(f"{rat(w)}*{rat(x)}")
                claim(proof, [f"{total(row)} = {rat(value)}"])
        for sign in (1, -1):
            extreme(proof, item, sign)
    a, b = [p["contrast"][k]["interval"] for k in p["labels"]]
    lo, hi = map(rat, p["halfwidth"])
    gap = rat(p["gap"])
    claim(
        proof,
        [
            f"{rat(a[0])}-{rat(b[1])}={gap}",
            f"{rat(p['linear']['scale'])} ≤ {gap}",
            f"0 ≤ {lo}",
            f"{lo} ≤ {hi}",
            f"{gap}=2*{lo}*{cost}",
        ],
    )
    if Q(p["gap"]) > 0:
        claim(proof, [f"0 < {gap}", f"0 < {cost}"])
    for triple in p.get("triple", {}).values():
        if triple["common"]:
            a, b = map(rat, triple["common"])
            checks = [f"{a} ≤ {b}"]
            for f in triple["families"].values():
                u, v = sorted(f["ends"], key=lambda x: Q(x[1]))
                checks.extend([f"{rat(u[1])} ≤ {a}", f"{b} ≤ {rat(v[0])}"])
            claim(proof, checks)


def certificate(report):
    z = segment.audit(report)
    proof = Certificates()
    proof.blocks.append("set_option maxRecDepth 10000")
    if "guard" in z:
        line(proof, z)
    else:
        plan(proof, z)
    return (
        "-- Checks the supplied bounds, weights, interval sums and quadratic extrema.\n"
        "-- The full calendar, signal compilation and physical hypotheses are external.\n"
        "import PhysicsCAS.Segment\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
