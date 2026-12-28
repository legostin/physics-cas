"""Primal and dual checks on compiled affine response tables."""

from fractions import Fraction as Q

from . import assay
from .assay_data import SIDES, compile_model, component, contrast
from .campaign_lean import Certificates
from .contrast import dot
from .evolve_lean import claim, rat
from .levels_models import difference

LEMMAS = tuple(
    "AssayLaw." + k
    for k in (
        "band",
        "vertices",
        "factor",
        "cancel",
        "sameSign",
        "opposite",
        "drift",
        "share",
        "commute",
        "dual",
        "rescale",
        "center",
        "disguise",
        "identical",
        "chargeError",
        "massError",
        "affine",
        "endpoint",
        "rays",
        "crossing",
        "orient",
        "exclude",
    )
)


def series(terms):
    return "(" + ("+".join(terms) or "(0:ℚ)") + ")"


def inner(a, b):
    return series(f"{rat(x)}*{rat(y)}" for x, y in zip(a, b, strict=True) if x and y)


def checks(p, lines):
    for i in range(0, len(lines), 6):
        claim(p, lines[i : i + 6])


def vector(d, n):
    return [Q(d.get(str(i), 0)) for i in range(n)]


def affine(p, model, side, w, value, ref=True):
    """Check the minimizing endpoints of an affine inequality on the whole box."""
    t = [c for c in model.corners if c.side == side]
    coef = []
    lines = []
    for i, a in enumerate(zip(*model.coefficients, strict=True)):
        unit = dot(model.ref, a) if ref else Q(i == 0)
        z = dot(w, a) - value * unit
        lines.append(f"{inner(w, a)}-{rat(value)}*{rat(unit)}={rat(z)}")
        coef.append(z)
    checks(p, lines)
    lower = [(coef[0], Q(1))]
    for j, a in enumerate(coef[1:]):
        x, y = sorted((min(c.point[j] for c in t), max(c.point[j] for c in t)), key=lambda x: a * x)
        if x != y:
            claim(p, [f"{rat(a)}*{rat(x)} ≤ {rat(a)}*{rat(y)}"])
        lower.append((a, x))
    claim(p, ["0 ≤ " + inner(*zip(*lower, strict=True))])


def support(p, w):
    for s in (-1, 1):
        positive = [s * a for a in w if s * a > 0]
        checks(p, [f"0 ≤ {rat(a)}" for a in positive])
        claim(p, [series(map(rat, positive)) + " = 1"])


def lower(p, model, w, margins, ref=True):
    for k, s in zip(SIDES, (-1, 1), strict=True):
        affine(p, model, k, [s * t for t in w], margins[k], ref)


def normals(p, model, d, kind):
    v = vector(d["prices"], len(model.corners))
    checks(p, [f"0 ≤ {rat(t)}" for t in v if t])
    if kind == "gap":
        for k in SIDES:
            a = [c.base if c.side == k else 0 for c in model.corners]
            claim(p, ["1 ≤ " + inner(v, a)])
    else:
        a = [c.base if kind == "sign" else 1 for c in model.corners]
        claim(p, [inner(v, a) + " = 1"])
    return v


def plan(p, model, d, kind):
    m = Q(d["value"])
    a, b = (Q(d["margins"][k]) for k in SIDES)
    w = [Q(d["weights"].get(k, 0)) for k in model.names]
    if m:
        support(p, w)
    claim(
        p,
        [
            f"0 ≤ {rat(a)}",
            f"0 ≤ {rat(b)}",
            f"{rat(a)}+{rat(b)}={rat(m)}"
            if kind == "gap"
            else f"{rat(a)}={rat(m)} ∧ {rat(b)}={rat(m)}",
        ],
    )
    lower(p, model, w, dict(zip(SIDES, (a, b), strict=True)), kind != "raw")
    v = normals(p, model, d, kind)
    u = list(map(Q, d["spread"]))
    for j, x in enumerate(u):
        col = [c.direction * c.values[j] for c in model.corners]
        claim(
            p,
            [f"{inner(v, col)}={rat(x)}", f"{rat(min(u))} ≤ {rat(x)}", f"{rat(x)} ≤ {rat(max(u))}"],
        )
    claim(p, [f"{rat(max(u))}-{rat(min(u))}={rat(m)}"])
    if kind != "raw" or not d["bias"]["stable"]:
        return
    bias = d["bias"]
    e = Q(bias["radius"])
    f, g = [bias[k] for k in SIDES]
    claim(
        p,
        [
            f"2*{rat(e)}={rat(m)}",
            f"{rat(f['amplitude'])}+{rat(g['amplitude'])}=1",
            f"0 < {rat(f['amplitude'])}",
            f"0 < {rat(g['amplitude'])}",
        ],
    )
    for i, coef in enumerate(model.coefficients):
        terms = []
        for r in (f, g):
            z = rat(r["offsets"][i])
            claim(p, [f"-{rat(e)} ≤ {z}", f"{z} ≤ {rat(e)}"])
            x = [1, *map(Q, r["point"])]
            terms.append(f"{rat(r['amplitude'])}*({inner(coef, x)}+{z})")
        claim(p, [f"{terms[1]}-{terms[0]}={rat(bias['shift'])}"])


def selected(p, model, r):
    w = list(map(Q, r["weights"]))
    margins = dict(zip(SIDES, map(Q, r["margins"]), strict=True))
    if Q(r["distance"]):
        claim(p, [series(rat(abs(t)) for t in w) + " = 1"])
    pairs = [contrast(model.catalog, key) for key in r["pairs"]]
    net = [dot(w, u) for u in zip(*pairs, strict=True)]
    checks(
        p, [inner(w, u) + "=" + rat(b) for u, b in zip(zip(*pairs, strict=True), net, strict=True)]
    )
    lower(p, model, net, margins)
    v = normals(p, model, r, "gap")
    delta = rat(r["distance"])
    claim(
        p,
        [
            series(rat(a) for a in margins.values()) + "=" + delta,
            *(f"0 ≤ {rat(a)}" for a in margins.values()),
        ],
    )
    for a in pairs:
        s = inner(v, [c.direction * dot(a, c.values) for c in model.corners])
        claim(p, [f"-{delta} ≤ {s}", f"{s} ≤ {delta}"])


def reading(p, model, entries, fit):
    k = fit["side"]
    t = [c for c in model.corners if c.side == k]
    rows = assay.system(t, fit["sign"], entries)
    v = vector(fit["weights"], len(t))
    b = vector(fit["prices"], len(rows))
    e = rat(fit["extra"])
    checks(p, [f"0 ≤ {rat(x)}" for x in v + b if x])
    claim(
        p,
        [
            f"0 ≤ {e}",
            series(rat(x) for x in b if x) + " ≤ 1",
            inner(b, [r[-1] for r in rows]) + "=" + e,
        ],
    )
    checks(p, [f"{rat(y)} ≤ {inner(a, v)}+{e}" for _, a, _, y in rows])
    checks(p, [inner(b, u) + " ≤ 0" for u in zip(*(r[1] for r in rows), strict=True)])


def certificate(report):
    r = assay.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 10000")
    model = compile_model(r["input"])
    claim(p, ["0 < " + rat(r["minimum"])])
    for k in SIDES:
        affine(p, model, k, model.ref, Q(r["minimum"]), False)
    for k, d in r["designs"].items():
        plan(p, model, d, k)
    for z in r["rounded"]:
        w = difference(*(component(model.names, z["pair"][key]) for key in ("A", "B")))
        support(p, w)
        lower(p, model, w, {k: Q(z["margin"]) for k in SIDES})
    if "triples" in r:
        selected(p, model, r["triples"])
    if "fits" in r:
        entries = assay.observations(model, r)
        for f in r["fits"]:
            reading(p, model, entries, f)
    return (
        "-- Response boxes, mixtures, upper bounds and measurement bands.\n"
        "-- Input compilation, search, rounding tolerance and catalog ranking are external.\n"
        "import PhysicsCAS.Assay\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
