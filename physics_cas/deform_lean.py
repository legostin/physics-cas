"""Kernel checks for dimension estimates, projected moments and interval inversion."""

from fractions import Fraction as Q

from . import deform
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = ("SortedMoments.stability",) + tuple(
    "DeformLaw." + t
    for t in (
        "roots",
        "recover",
        "gram",
        "probes",
        "mask",
        "primitive",
        "leading",
        "disk",
        "real_part",
        "cauchy",
        "endpoints",
        "wall_step",
        "count_zeros",
        "short_ratio",
        "shell_step",
        "barrier",
        "high_step",
        "high_tail",
        "wall_seed",
        "large",
        "Tables.contributions",
        "Tables.errors",
        "Tables.mark",
        "PolygonPair.offset",
        "PolygonPair.separation",
    )
)


def tables(p, r):
    p.claim(
        "(List.range 14).all (fun i => DeformLaw.Tables.small (i+2)) = true",
        "exact DeformLaw.Tables.contributions",
    )
    p.claim(
        "(List.range 23).all (fun i => DeformLaw.Tables.safe (i+2)) = true",
        "exact DeformLaw.Tables.errors",
    )
    for row in r["finite"]:
        n = row["n"]
        units = Q(row["mass"]) * 10**6
        error, limit, square = map(rat, (row["error"], row["limit"], row["wall_sq"]))
        mass = rat(row["mass"])
        facts(
            p,
            [
                f"DeformLaw.Tables.mass {n} = {int(units)}",
                f"{square}*{mass}^2 ≤ {error}^2",
                f"0<{error} ∧ {error}<{limit}",
            ],
        )
    h = rat(r["high_sq"])
    w, a, x = map(rat, (r["growth"], r["marked"], r["next"]))
    facts(p, [f"(49:ℚ)*{h}≤((3:ℚ)/500)^2", f"{w}*{a}/2+3/500 = {x}", f"{x}<1/2"])


def sign(p, r):
    c = r["coefficient"]
    n, m = c["n"], c["m"]
    lo, hi = map(rat, c["response"])
    facts(p, [f"1≤{m} ∧ {m}≤{n}", f"{lo} ≤ {hi}", f"0 < {lo}" if c["sign"] > 0 else f"{hi}<0"])
    if m == 1:
        facts(p, [f"{lo} = {hi} ∧ {n}*{lo} = -4"])
        return
    a, b = map(rat, c["ratio"])
    x, y = map(rat, c["mass"])
    t = rat(c["center"])
    u, v = map(rat, c["finite"])
    e, w, h = map(rat, (c["error"], c["price"], c["unresolved"]))
    facts(
        p,
        [
            f"0 < {x} ∧ {x} ≤ {y}",
            f"1/16 ≤ {a} ∧ {a} ≤ {b} ∧ {b} ≤ 31/16",
            f"0≤{h} ∧ 0<{w} ∧ {w}*{h}≤{e}",
            f"{a}≤1/16 ∨ {a}≤{u}-{e}",
            f"31/16≤{b} ∨ {v}+{e}≤{b}",
        ],
    )
    for i in (x, y):
        for j in (a, b):
            facts(p, [f"{lo}*{i} ≤ {t}*{j} ∧ {t}*{j} ≤ {hi}*{i}"])
    if "odd_ring" in r:
        low, high = map(rat, r["odd_ring"]["value"])
        j = 1 if r["odd_ring"]["sign"] > 0 else 3
        facts(p, [f"{m}%4={j}", f"{low}≤{high}", f"0<{low}" if j == 1 else f"{high}<0"])


def moment(v, k):
    return "(" + "+".join(f"{rat(t)}^{k}" for t in v) + ")"


def compare(p, r):
    for k, w in enumerate(r["squared"], 1):
        facts(p, [f"0<{rat(w)}" if k == r.get("degree") else f"{rat(w)}=0"])
    if r["status"] == "permutation":
        facts(p, [f"{len(r['rows'])}=0", f"0<{r['n']}"])
    if r["status"] != "distinct":
        return
    a, b = r["projected"]
    m = r["degree"]
    d = rat(r["difference"])
    for k in range(1, m + 1):
        facts(p, [f"{moment(a, k)} - {moment(b, k)} = {d if k == m else 0}"])
    u, v = map(rat, r["gap"])
    facts(p, [f"0 < {u}*{v}"])
    for x in r["coefficient"]["response"]:
        facts(p, [f"{u}≤{d}*{rat(x)} ∧ {d}*{rat(x)}≤{v}"])


def prediction(p, r):
    a, b = map(rat, r["mass"])
    facts(p, [f"0<{a} ∧ {a}≤{b}"])
    s = r["input"]
    v = [Q(j, s["grid"]) for j in s["values"]]
    for k, (row, t) in enumerate(zip(r["expansion"], r["ratios"], strict=True), 1):
        x, y = map(rat, row["value"])
        c, d = map(rat, t)
        e, f = map(rat, (row["error"], row["fixed"]))
        facts(p, [f"{moment(v, k)}={rat(row['moment'])}", f"0≤{e} ∧ {x}≤{y}"])
        for i in (a, b):
            facts(p, [f"({c}-{f})*{i} ≤ {x}-{e}", f"{y}+{e}≤({d}-{f})*{i}"])


def inverse(p, r):
    prev = r["total"]
    for row, t in zip(r["history"], r["input"]["ratios"], strict=False):
        a, b = map(rat, t)
        n = row["remaining"]
        facts(p, [f"{row['start']} = {prev} ∧ {row['inside']}≤{n} ∧ {n}≤{prev}", f"{a}≤{b}"])
        prev = n
        if row["below"] is not None:
            facts(p, [f"{rat(row['below'])}<{a}"])
        if row["above"] is not None:
            facts(p, [f"{b}<{rat(row['above'])}"])
    facts(p, [f"{r['inside']}≤{r['count']} ∧ {r['count']}={prev}"])
    for row in r["sample"]:
        v = [Q(t, r["input"]["grid"]) for t in row["values"]]
        for k, (x, y) in enumerate(zip(r["input"]["ratios"], row["predicted"], strict=True), 1):
            a, b = map(rat, x)
            c, d = map(rat, y)
            facts(p, [f"{moment(v, k)}={rat(row['moments'][k - 1])}", f"{c}≤{d}"])
            if row["inside"]:
                facts(p, [f"{a}≤{c} ∧ {d}≤{b}"])
            else:
                facts(p, [f"{c}≤{b} ∧ {a}≤{d}"])


def precision(p, r):
    n = r["input"]["dimension"]
    e, f = rat(r["input"]["epsilon"]), r["factor"]
    a, b, t, c, l, m = map(
        rat, (r["lower"], r["upper"], r["example_scale"], r["cost"], r["price"], r["mass_floor"])
    )
    facts(
        p,
        [
            f"0<{a} ∧ {a}≤{b} ∧ {b}≤2",
            f"0<{t} ∧ {t}≤1",
            f"{a}*{n}^2=2*{t}",
            f"{c}*{t}^{n}≤{e}",
            f"{b}=2 ∨ {f}^{n}*2*8^{n - 1}*{l}*{e}≤{b}^{n}",
        ],
    )
    for row in r["orders"]:
        x = rat(row["diagonal"][0])
        u, v, w = map(rat, (row["finite"], row["tail"], row["cost"]))
        facts(p, [f"0<{x} ∧ {w}≤{l}", f"{m}+{u}+{v} ≤ {x}*{w}*{m}"])
    facts(p, [f"{c}*2^{n - 2}={n}*{rat(r['orders'][-1]['diagonal'][1])}"])


def certificate(report):
    r = deform.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 16000000\nset_option maxRecDepth 24000")
    if "coefficient" in r:
        sign(p, r)
    kind = r["input"]["mode"]
    if kind != "coefficient":
        {
            "theorem": tables,
            "compare": compare,
            "measure": prediction,
            "recover": inverse,
            "precision": precision,
        }[kind](p, r)
    return (
        "-- Analytic expansion, lattice tail, input enumeration and interval construction are external.\n"
        "-- Check the integer reduction, projected power sums and interval endpoint comparisons.\n"
        "import PhysicsCAS.Deform\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
