"""Proofs of projection, integer Gram lower bounds and local margins.

The interval API computes bounds on the actual jets. Here we only use
the enclosures, not any numerical factorisation or root finder.
"""

from fractions import Fraction as Q
from itertools import pairwise

from . import flux
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = tuple(
    group + "." + name
    for group, names in (
        ("FluxClass", "usable realizes inverse full onto unique determines defined small spacing"),
        ("FluxGraph", "parity residual mixed classification"),
        ("Flux", "both reverse mirror_w opposite same emptySlope decreasing negativeSlope middle"),
        ("Minimum", "growth interval isolate transverse"),
        ("GramFloor", "sum_eq gram small floor integer"),
    )
    for name in names.split()
)


def q(v):
    return rat(Q(v))


def args(row):
    return " ".join(f"({v})" for v in row)


def raw(nums):
    return "⟨" + ",".join(map(str, nums)) + "⟩"


def integers(p, row, fiber=None):
    t = args(row["flux"])
    if row.get("raw") is None:
        p.claim("¬ FluxClass.image " + t, "unfold FluxClass.image\n  decide +kernel")
        return
    a = raw(row["raw"])
    z = f"FluxClass.available {a} ∧ FluxClass.projects {a} {t}"
    p.claim(z, "unfold FluxClass.available FluxClass.projects\n  decide +kernel")
    if fiber is not None:
        p.claim(f"FluxClass.lift {t} {args(fiber)} = {a}", "decide +kernel")


def matrix(m):
    return "![" + ",\n  ".join("![" + ",".join(map(str, row)) + "]" for row in m) + "]"


def gram(p, index, g):
    a, b = "hess" + str(index), "factor" + str(index)
    n = len(g["hessian"])
    k, d = g["residual"], g["diagonal"]
    for key, name in (("hessian", a), ("factor", b)):
        p.blocks.append(f"def {name} : GramFloor.Square {n} ℤ :=\n  {matrix(g[key])}")
    p.claim(
        f"∀ H : GramFloor.Square {n} ℝ, (∀ i j, |H i j - ({a} i j:ℝ)| ≤ 1) →\n"
        f"    ∀ x, (({d}:ℝ) - (1+{k})*{n}) * (∑ i, (x i)^2) ≤ GramFloor.form H x",
        f"intro H close x\n  exact GramFloor.integer H {a} {b} {d} {k} (by decide) (by decide +kernel) close x",
    )


def minimum(p, i, row):
    t = row["proof"]
    g = t["gram"]
    a, b = q(t["center_floor"]), q(t["hessian_floor"])
    r, m = q(t["radius"]), q(t["third"])
    res = q(t["gradient"])
    gram(p, i, g)
    facts(
        p,
        [
            f"{a} * {q(g['grid'])} ≤ {q(g['diagonal'])} - 10*(1+{q(g['residual'])})",
            f"{a} - {r}*{m} = {b}",
            f"0 < {b} ∧ 0 < {q(t['wall_floor'])}",
            f"0 ≤ {res} ∧ 2*{res} < {b}*{r}",
            f"{res} ≤ {b}*{q(t['position_error'])}",
            *[f"0 < {q(v)}" for v in t["ldl"]],
        ],
    )
    e = flux.energy(row)
    order = [f"{q(e.lo)} ≤ {q(e.hi)}"]
    if e.lo > 0:
        order.append(f"0 < {q(e.lo)}")
    elif e.hi < 0:
        order.append(f"{q(e.hi)} < 0")
    facts(p, order)


def difference(p, u, v, delta):
    lo, hi = map(q, delta)
    facts(
        p,
        [
            f"{q(v['energy'][0])} - {q(u['energy'][1])} = {lo}",
            f"{q(v['energy'][1])} - {q(u['energy'][0])} = {hi}",
            f"{lo} ≤ {hi}",
            *([f"0 < {lo}"] if Q(delta[0]) > 0 else []),
        ],
    )


def certificate(report):
    r = flux.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 16000000\nset_option maxRecDepth 16000")
    s = r["input"]
    if r["status"] == "lifted":
        integers(p, r, r["fiber"])
    elif r["status"] == "outside":
        if "raw" in s:
            p.claim(
                "¬ FluxClass.available " + raw(s["raw"]),
                "unfold FluxClass.available\n  decide +kernel",
            )
        else:
            integers(p, s)
    if s["mode"] == "window":
        vals = {t["flux"][-1] for t in r["rows"]}
        facts(
            p,
            [
                f"({z}:ℤ)%4 " + ("=" if z in vals else "≠") + " 2"
                for z in range(s["low"], s["high"] + 1)
            ],
        )
        for z in r["zero_runaway"]:
            p.claim(f"FluxClass.image 0 0 {z}", "unfold FluxClass.image\n  decide +kernel")
        for (x, y), d in zip(pairwise(r["rows"]), r["gaps"], strict=True):
            difference(p, x, y, d)
    if s["mode"] == "sign":
        difference(p, *r["rows"], r["same_minus_opposite"])
    for i, row in enumerate(r.get("rows", [])):
        integers(p, row)
        minimum(p, i, row)
    return (
        "-- Projection and conditional curvature bounds. The interval evaluation of the potential is external.\n"
        "import PhysicsCAS.Flux\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
