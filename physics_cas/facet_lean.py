"""Exact checks for a candidate anchor, prices, a ray and its leading sign."""

import itertools

from . import facet
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = tuple(
    namespace + "." + k
    for namespace, keys in (
        ("AxisRemoval", ("mode_bound", "term_bound", "delete")),
        ("FaceCriterion", ("scale", "stable", "unstable", "criterion")),
        ("FaceOrder", ("maximum",)),
        ("SupportPlane", ("tangent", "plane", "contact")),
        ("AffineRays", ("leading", "positive", "negative")),
        ("FaceContact", ("mean", "contact")),
        ("FaceInterior", ("mixed", "strict")),
        ("FaceGap", ("boundary",)),
        ("Separation", ("prices", "separate")),
        ("BoxTail", ("step", "bound")),
        ("FourCube", ("cubes",)),
        ("HiddenEscape", ("counterexample",)),
        ("Facet", ("plane", "contact", "majorize", "bounded", "witness")),
    )
    for k in keys
)


def add(items):
    return "(" + "+".join(items) + ")"


def lower_upper(pair):
    return tuple(map(rat, pair))


def ray_checks(p, r, a):
    n = r["n"]
    m = r["power"]
    facts(
        p,
        [
            f"2≤{n} ∧ {n}<{m}",
            f"0<{a[0]}",
            *[f"{x}≤{y}" for x, y in itertools.pairwise(a)],
        ],
    )
    op = "=" if r["gap"] == "equal" else "<"
    facts(p, [f"{a[0]}{op}{a[-2]}"])
    x, y = lower_upper(r["straight"])
    for t in r["rays"]:
        z = rat(t["cost"])
        i, j = lower_upper(t["cube"])
        l, h = lower_upper(t["ratio"])
        facts(
            p,
            [
                f"0 < {z} ∧ {z}={add(a[: t['size']])}",
                f"{l}*{z}={i} ∧ {h}*{z}={j}",
                f"{x}≥{l} ∧ {h}≤{y}",
            ],
        )
    facts(p, [" ∨ ".join(f"{x}={rat(t['ratio'][0])}" for t in r["rays"])])


def plane_checks(p, r, a):
    s = r["face"]
    d = len(a)
    l, h = lower_upper(s["head"])
    f, g = lower_upper(s["value"])
    v, w = lower_upper(s["price"])
    r1, r2 = lower_upper(s["ratio"])
    rest = rat(s["tail"])
    facts(
        p,
        [
            f"0<{f} ∧ {f}≤{l} ∧ {l}≤{h}",
            f"0≤{rest} ∧ {h}+{rest}≤{g}",
            f"0<{v} ∧ {v}≤{w}",
            f"{r1}*{w}≤{f} ∧ {g}≤{r2}*{v}",
        ],
    )
    o = s["outer"]
    cut = r["input"]["cut"]
    inner = o["inner"]
    small = min(t["square"] for t in s["axes"])
    large = max(t["square"] for t in s["axes"])
    facts(
        p,
        [
            f"{inner}*{large}≤{cut}*{small}",
            f"{rat(o['prefix'])}+{d}*{rat(o['allowance'])}={d}*{rat(o['full'])}",
        ],
    )
    costs = [[], []]
    for j, t in enumerate(s["axes"]):
        u, z = lower_upper(t["x"])
        g1, g2 = lower_upper(t["plane"])
        i, q = lower_upper(t["share"])
        al = rat(o["prices"][j])
        x = t["square"]
        value = f"({rat(small)}/{x})^{r['power']}"
        facts(
            p,
            [
                f"0<{u} ∧ {u}^2≤{value} ∧ {value}≤{z}^2",
                f"0≤{i} ∧ {i}≤{q}",
                f"{g1}*{z}≤{i}",
                f"{q}+{rest}/{t['copies']}≤{g2}*{u}",
                f"{g2}≤{rat(s['weighted'])}*{a[j]}",
                f"{q}≤({al}-{rat(o['allowance'])})*{u}",
                f"{al}≤{rat(s['uniform'])}*{a[j]}",
            ],
        )
        for terms, coord in zip(costs, [u, z], strict=True):
            terms.append(f"{a[j]}*{coord}")
    facts(p, [f"{v}≤{add(costs[0])}", f"{add(costs[1])}≤{w}"])
    low, upper = lower_upper(r["critical"])
    x = rat(r["straight"][0])
    base = rat(r["fallback"])
    facts(
        p,
        [
            f"{low}={x} ∨ {low}={r1}",
            f"{d}*{base}*{a[0]}={rat(r['rays'][-1]['cube'][1])}",
            f"{upper}={base} ∨ {upper}={rat(s['weighted'])} ∨ {upper}={rat(s['uniform'])}",
            f"0<{low} ∧ {low}≤{upper}",
        ],
    )
    if r["separator"]:
        t = rat(r["separator"])
        facts(p, [f"{rat(r['straight'][1])}<{t} ∧ {t}<{low}"])


def decision(p, r):
    if not r["scale"]:
        return
    t = rat(r["scale"])
    l, h = lower_upper(r["critical"])
    facts(p, [f"0<{t}"])
    if r["radial"] == "rise":
        facts(p, [f"{rat(r['straight'][1])}<{t}"])
    if r["status"] == "escape":
        path = r["path"]
        v = list(map(rat, path["velocity"]))
        a = list(map(rat, path["squares"]))
        k = len(path["first"])
        cost = r["rays"][k - 1] if r["radial"] == "escape" else r["face"]
        z = rat(cost["cost"]) if "cost" in cost else rat(cost["price"][1])
        f = rat((cost.get("cube") or cost["value"])[0])
        facts(
            p,
            [
                f"{t}<{l}",
                f"{add(v)}=0",
                "*".join(a) + "=1",
                f"{t}*{z}-{f}={rat(path['leading'][1])} ∧ {t}*{z}<{f}",
            ],
        )
        for j, velocity in enumerate(v):
            op = "=" if j in path["first"] else "<"
            facts(p, [f"(-1:ℚ){op}{velocity}", f"0<{a[j]}"])
    elif r["status"] == "open":
        facts(p, [f"{l}≤{t} ∧ {t}<{h}"])
    else:
        op = "<" if r["status"] == "confined" else "="
        facts(p, [f"{h}{op}{t}"])
    if "crossings" in r:
        for key in ("lower", "upper"):
            bounds = r["crossings"][key]
            if not bounds:
                continue
            facts(p, [f"{rat(bounds[0]['q'])}<{rat(bounds[1]['q'])}"])
            left, right = bounds if key == "lower" else bounds[::-1]
            facts(p, [f"0<{rat(left['energy'][0])} ∧ {rat(right['energy'][1])}<0"])


def certificate(report):
    r = facet.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 18000000\nset_option maxRecDepth 24000")
    a = [rat(r["prices"][i]) for i in r["order"]]
    ray_checks(p, r, a)
    plane_checks(p, r, a[:-1])
    decision(p, r)
    return (
        "-- The four-axis example and general separation theorem do not rely on the following intervals.\n"
        "-- Verify arithmetic after external summation of the weighted shells and tail estimation.\n"
        "import PhysicsCAS.Facet\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
