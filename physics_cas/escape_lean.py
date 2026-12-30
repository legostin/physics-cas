"""Exact arithmetic of the price test, collapsing rays and primal/dual certificates."""

from fractions import Fraction as Q

from . import escape
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = tuple(
    a + "." + k
    for a, names in (
        (
            "SubsetMeans",
            ("support", "compare", "balance", "centered", "omitted", "recount", "bound"),
        ),
        ("ShapeBound", ("product", "aligned", "major", "global", "stabilize", "sharp")),
        ("EscapeLaw", ("factors", "reduction", "threshold", "insufficient", "dual", "jensen")),
        ("MellinBox", ("gamma", "expand", "transform", "mass")),
        ("RadialSeries", ("monotone", "uniform", "bound", "convergence")),
        ("Rectangular", ("gamma", "converge", "center", "at_zero", "stable", "unstable")),
    )
    for k in names
)


def add(y):
    return "(" + ("+".join(y) or "(0:ℚ)") + ")"


def dot(a, b):
    return add(f"{rat(x)}*{rat(y)}" for x, y in zip(a, b, strict=True) if Q(x) and Q(y))


def collapse(p, h):
    facts(p, [f"{add(map(rat, h))}=0", *[f"-1≤{rat(x)}" for x in h]])


def price(p, z):
    n, e = z["n"], z["power"]
    facts(p, [f"2≤{n} ∧ {n}<{e} ∧ {n}≤{z['cut']}"])
    for row in z["faces"]:
        d = row["d"]
        a, b = map(rat, row["head"])
        v = rat(row["tail"])
        x, y = map(rat, row["per_axis"])
        facts(p, [f"0<{x} ∧ {d}*{x}≤{a}", f"{a}≤{b} ∧ 0≤{v} ∧ {b}+{v}≤{d}*{y}"])
    x, y = map(rat, z["critical"])
    a, b = map(rat, z["cube"])
    u, v = map(rat, z["constant"])
    facts(p, [f"{u}≤{a}-{n}*{y} ∧ {b}-{n}*{x}≤{v}"])
    if "physical" in z:
        c, d = map(rat, z["prefactor"])
        i, j = map(rat, z["physical"])
        facts(p, [f"0<{c} ∧ {c}≤{d}", f"{i}≤{c}*{x} ∧ {d}*{y}≤{j}"])
    r, A = map(rat, (z["rate"], z["price"]))
    t = z["status"]
    if t == "minimum":
        facts(p, [f"{r}={e} ∧ {y}≤{A}"])
    elif t == "escape":
        h = z["ray"]
        k = h["shrinking"]
        g = rat(z["faces"][k - 1]["per_axis"][0])
        facts(p, [f"0<{k} ∧ {k}<{n}", f"{A}=0 ∨ {r}<{e} ∨ ({r}={e} ∧ {k}*{A}<{k}*{g})"])
        collapse(p, h["direction"])
    elif t == "confined":
        facts(p, [f"0<{A} ∧ {e}<{r}"])
    else:
        facts(p, [f"{x}≤{A} ∧ {A}<{y} ∧ {r}={e}"])


def game(p, z):
    n = z["n"]
    w = [list(map(Q, a)) for a in z["input"]["powers"]]
    optimum = rat(z["rate"])
    e = z["input"]["power"]
    for t in z["facets"]:
        i = t["axis"]
        r = rat(t["rate"])
        h = t["direction"]
        a = t["mix"]
        collapse(p, h)
        facts(
            p,
            [
                f"{rat(h[i])}= -1",
                f"{optimum}≤{r}",
                f"{add(map(rat, a))}=1",
                *[f"0≤{rat(x)}" for x in a],
            ],
        )
        for j, row in enumerate(w):
            op = "=" if j in t["active"] else "<"
            facts(p, [f"-{dot(row, h)}{op}{r}"])
        for j in range(n):
            if j == i:
                continue
            col = [sum(x) - n * x[j] for x in w]
            op = "=" if z.get("simultaneous") else "≤"
            facts(p, [f"{r}{op}{dot(a, col)}"])
    t = z["facets"][z["axis"]]
    facts(p, [f"{rat(t['rate'])}={optimum}"])
    if z["status"] == "confined":
        facts(p, [f"{e}<{optimum}"])
    if z["status"] == "escape":
        if Q(z["rate"]) != e:
            facts(p, [f"{optimum}<{e}"])
        else:
            if "ray" in z:
                t = z["ray"]
                collapse(p, t["direction"])
                for j, row in enumerate(w):
                    op = "=" if j in t["active"] else "<"
                    facts(p, [f"-{dot(row, t['direction'])}{op}{e}"])
            cost = add(rat(z["input"]["prices"][j]) for j in t["active"])
            facts(p, [f"{cost}<{rat(t['negative_lower'])}"])
    if z["status"] == "bounded":
        for j, (x, y) in enumerate(zip(z["sufficient"], z["input"]["prices"], strict=True)):
            a = rat(z["critical"][1])
            if z["simultaneous"]:
                factors = [add(rat(t["mix"][j]) for t in z["facets"])]
            else:
                factors = [f"{n}*{rat(t['mix'][j])}" for t in z["facets"]]
            facts(p, [f"{rat(x)}≤{rat(y)}", *[f"{a}*{b}≤{rat(x)}" for b in factors]])


def certificate(report):
    r = escape.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 16000000\nset_option maxRecDepth 24000")
    if "facets" in r:
        game(p, r)
    elif "critical_power" in r:
        n, k = r["n"], r["size"]
        u, v = rat(r["rate"]), rat(r["critical_power"])
        e, w = r["input"]["power"], rat(r["input"]["strength"])
        op = {"open": "=", "escape": "<", "confined": ">"}[r["status"]]
        facts(p, [f"{n - 1}*{u}={n - k}*{w}", f"{n - k}*{v}={n - 1}*{e}", f"{u}{op}{e}"])
        facts(p, [f"({n - 1}:ℚ)*{rat(r['direction'][-1])}=1"])
    else:
        for z in r.get("groups", [r]):
            price(p, z)
    return (
        "-- The Mellin inequality and the finite game are independent of the numerical shell algorithm.\n"
        "-- Test the recorded endpoints and primal/dual arithmetic. Lattice counting is external.\n"
        "import PhysicsCAS.Escape\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
