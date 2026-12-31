"""Arithmetic for matching boxes, local Gram bounds and discrete neighbours."""

from fractions import Fraction as Q
from itertools import combinations

from . import flux_lean as fl
from . import matching
from .campaign_lean import Certificates
from .casimir_lean import facts
from .flux_lean import q

LEMMAS = tuple(
    f"{group}.{name}"
    for group, names in (
        ("LocalInverse", "fixed nonsingular isolate response"),
        ("Matching", "adjacent next excludes disjoint distinguish curvature uniform ambiguity"),
        ("Minimum", "growth interval isolate transverse"),
        ("GramFloor", "sum_eq gram small floor integer"),
    )
    for name in names.split()
)


def continuous(p, i, row):
    w = row["proof"]
    g = w["gram"]
    fl.gram(p, i, g)
    inv, res, err, speed, r, limit, k, floor, wall, m, third, h = [
        q(w[name])
        for name in (
            "inverse_bound",
            "residual",
            "derivative_error",
            "speed",
            "radius",
            "domain",
            "contraction",
            "field_floor",
            "wall_floor",
            "center_floor",
            "third",
            "full_hessian_bound",
        )
    ]
    facts(
        p,
        [
            f"0 < {r} ∧ {r} ≤ {limit}",
            f"0 ≤ {k} ∧ {k} < 1",
            f"0 < {inv} ∧ 0 ≤ {res} ∧ 0 ≤ {err}",
            f"{third}+{h}+{third}*{limit}+26 ≤ {speed}",
            f"{inv}*({err}+{speed}*{r}) ≤ {k}",
            f"{inv}*{res}+{k}*{r} < {r}",
            f"{m}*{q(g['grid'])} ≤ {q(g['diagonal'])}-10*(1+{q(g['residual'])})",
            f"{m}-{third}*{r} = {floor}",
            f"0 < {floor} ∧ 0 < {wall}",
        ],
    )
    items = []
    for entry in w["responses"]:
        u, v, rad = [q(entry[k]) for k in ("row_norm", "column_norm", "radius")]
        items.append(f"{u}*{v}*({err}+{speed}*{r}) ≤ (1-{k})*{rad}")
    for block in row["response"].values():
        for a, b in block.values():
            items.append(f"{q(a)} ≤ {q(b)}")
            if Q(a) > 0:
                items.append(f"0 < {q(a)}")
            elif Q(b) < 0:
                items.append(f"{q(b)} < 0")
    for key, value in zip(
        ("x", "G", "Z"), (row["controls"][0], row["controls"][2], row["center"][6]), strict=True
    ):
        a, b = map(q, row[key])
        v = q(value)
        if Q(value) > 0:
            items.extend([f"{a} ≤ {v}*(1-{r})", f"{v} ≤ {b}*(1-{r})"])
        else:
            items.extend([f"{a}*(1-{r}) ≤ {v}", f"{v}*(1-{r}) ≤ {b}"])
    odd = row["nearest_odd"]
    lo, hi = map(q, row["x"])
    items.extend([f"({odd}:ℤ)%2=1", f"{q(odd)}-1 < {lo}", f"{hi} < {q(odd)}+1"])
    if row["excludes_odd_x"]:
        items.append(f"{hi} < {q(odd)} ∨ {q(odd)} < {lo}")
    facts(p, items)


def certificate(report):
    r = matching.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 22000000\nset_option maxRecDepth 20000")
    fl.minimum(p, 0, r["reference"])
    if "solutions" in r:
        for i, row in enumerate(r["solutions"], 1):
            continuous(p, i, row)
        for a, b in combinations(r["solutions"], 2):
            for name in ("x", "planck_squared") if r["distinct_masses"] else ("x",):
                x, y = sorted([a[name], b[name]], key=lambda pair: Q(pair[0]))
                facts(p, [f"{q(x[1])} < {q(y[0])}"])
    else:
        for i, row in enumerate(r["sectors"], 1):
            fl.integers(p, row, row["fiber"])
            fl.minimum(p, i, row)
        a, b = r["sectors"]
        t = q(r["input"]["energy"])
        facts(p, [f"{q(a['energy'][1])} < {t}", f"{t} < {q(b['energy'][0])}"])
        fl.difference(p, a, b, r["gap"])
        x, y, z = a["flux"]
        m = b["flux"][2]
        p.claim(
            f"∀ w : ℤ, {z} < w → w < {m} → ¬ FluxClass.image ({x}) {y} w",
            f"exact (Matching.next (x:={x}) (y:={y}) (z:={z}) (by unfold FluxClass.image; decide +kernel)).2",
        )
    return (
        "-- The local inverse theorem and enclosure arithmetic. Analytic estimates and interval jets are external.\n"
        "import PhysicsCAS.Matching\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
