"""Check products by polynomial division and certify metric arithmetic."""

from fractions import Fraction as Q

from . import torus
from .campaign_lean import Certificates
from .evolve_lean import claim, rat
from .shield_fourier import Group, cyclotomic
from .torus_masks import check
from .torus_metric import LOW

LEMMAS = ("ShieldLaw.cancel",) + tuple(
    "TorusLaw." + k
    for k in (
        "common",
        "mass",
        "gauge",
        "distinct",
        "product",
        "squareSum",
        "cross",
        "pullback",
        "metric",
        "impossible",
        "positive",
        "five",
        "line",
        "dimension",
        "flatJet",
        "peak",
        "truncation",
        "deficit",
        "cubic",
        "descent",
        "collapse",
        "conjugate",
        "odd",
        "coprime",
    )
)


def quotient(a, f):
    check(f and f[-1] == 1, "Делитель должен быть унитарным")
    v = list(a)
    q = [0] * max(0, len(v) - len(f) + 1)
    for j in reversed(range(len(q))):
        q[j] = v[j + len(f) - 1]
        for k, t in enumerate(f):
            v[k + j] -= q[j] * t
    check(not any(v))
    return q


def expr(v):
    return "(" + ("+".join(f"({a})*z^{i}" for i, a in enumerate(v) if a) or "0") + ")"


def product(p, n, w, e, target):
    f = cyclotomic(n)
    a = [0] * n
    for t, k in zip(w, e, strict=True):
        a[k] += t
    b = expr(a)
    a[0] -= target
    q = quotient(a, f)
    goal = f"∀ z : ℂ, {expr(f)}=0 → {b}={target}"
    if goal not in p.checked:
        p.claim(goal, "intro z h\n  " + (f"linear_combination {expr(q)} * h" if any(q) else "ring"))
        p.checked.add(goal)


def obstruction(p, n, x, y, data):
    unit = data["unit"]
    p.blocks.append(f"def ex : Fin {n} → ℕ := !{x}\ndef ey : Fin {n} → ℕ := !{y}")
    header = f"∀ (z : ℂ), IsPrimitiveRoot z {n} → "
    body = f"∀ w : Fin {n} → ℤ, (∑ i, (w i:ℂ)*z^(ex i))=1 → (∑ i, (w i:ℂ)*z^(ey i))=-1 → False"
    if data["kind"] == "conjugate":
        p.claim(
            header + body,
            f"intro z hz w hx hy\n  exact TorusLaw.conjugate (k:={unit}) (by decide) hz "
            "(by decide +kernel) w ex ey (by decide +kernel) hx hy",
        )
        return
    m, r = data["period"], data["prime"]
    a = 0
    while r**a * m < n:
        a += 1
    check(r**a * m == n)
    header += (
        f"∀ (F : Type) [Field F] [CharP F {r}] [NeZero ({m}:F)] (u : F), "
        f"IsPrimitiveRoot u {m} → (1:F) ≠ -1 → "
    )
    p.claim(
        header + body,
        f"intro z hz F _ _ _ u hu h2 w hx hy\n  have : Fact (Nat.Prime {r}) := ⟨by decide +kernel⟩\n  "
        f"exact TorusLaw.odd (a:={a}) (p:={r}) (k:={unit}) (by decide) hz hu "
        "(by decide +kernel) h2 w ex ey (by decide +kernel) hx hy",
    )


def masks(p, z, g):
    n = g.order
    x, y = [[int(s * n) for s in v] for v in zip(*g.nodes(), strict=True)]
    r = z["products"]
    for k, d in r["masks"].items():
        if d["count"]:
            w = [int(i in d["subset"]) for i in range(n)]
            product(p, n, w, x, int(k))
            product(p, n, w, y, -int(k))
            if z["input"]["include"]:
                claim(p, [f"0 ∈ ({d['subset']} : List ℕ)"])
    data = r["integer"]
    if "positive" in data:
        w = data["positive"]
        product(p, n, w, x, 1)
        product(p, n, w, y, -1)
        if data["kind"] == "coprime":
            u, v = data["primes"]
            l, h = data["coefficients"]
            claim(p, [f"({l}:ℤ)*{u}+({h})*{v}=1"])
    else:
        obstruction(p, n, x, y, data)


def resonance(g, i, j, yes):
    a, b, k = g.a, g.b, g.k
    left = f"({j}:ℤ) % {b} = 0"
    right = f"(({i}:ℤ)*{b}+({j})*{k}) % {a * b} = 0"
    return ("" if yes else "¬ ") + f"({left} ∧ {right})"


def orthogonal(p, g, power):
    claim(p, [resonance(g, i, j, False) for i, j in LOW])
    a, b = power["indices"]
    claim(p, [resonance(g, a, b, True), f"|({a}:ℤ)| + |({b}:ℤ)| = {power['order']}"])


def metric(p, g, d):
    orthogonal(p, g, d["active_power"])
    x, q, t = map(rat, (d["target"], d["active"], d["deficit"]))
    op = "=" if not Q(d["deficit"]) else ("<" if Q(d["deficit"]) < 0 else ">")
    claim(p, [f"0 < {x}", f"{g.order}*{x}^2/8={q}", f"{q}+{t}={x}", f"{t} {op} 0"])
    if "extra" not in d:
        return
    a = d["extra"]
    n, h = a["size"], a["slope"]
    r, s = a["wind"]
    orthogonal(p, Group(n, 1, h), a["power"])
    claim(
        p,
        [
            resonance(g, r * n, 0, True),
            resonance(g, h * r, -s, True),
            resonance(g, *a["power"]["harmonic"], True),
        ],
    )
    for i, u in zip(a["wind"], a["squares"], strict=True):
        claim(p, [f"0 < {rat(u)}", f"{n}*{i}^2*{rat(u)}=2*{t}"])


def certificate(report):
    z = torus.audit(report)
    p = Certificates()
    g = Group.parse(z["input"]["scheme"])
    p.blocks.append("set_option maxRecDepth 12000\nopen Matrix")
    if z["status"] == "common":
        a, b = g.nodes()[z["other"]]
        claim(p, [f"0 < {rat(a)} ∨ 0 < {rat(b)}", f"{rat(a)} < 1", f"{rat(b)} < 1"])
    else:
        masks(p, z, g)
        metric(p, g, z["kinetic"])
    return (
        "-- Polynomial identities and arithmetic after compiling the group and targets.\n"
        "-- Enumeration, field reduction and physical interpretation remain external.\n"
        "import PhysicsCAS.Torus\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
