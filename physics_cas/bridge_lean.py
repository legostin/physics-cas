"""Instantiate the selected law on the given rational inputs in Lean."""

from fractions import Fraction as Q
from itertools import product

from .bridge_models import check, read, signed
from .relation_lean import RelationProof
from .synthesis_lean import _real

LEMMAS = tuple(
    "Bridge." + s
    for s in (
        "minimax",
        "contact",
        "dominance",
        "superposition",
        "relative",
        "cancellation",
        "reduced",
        "correction",
        "rectangle",
    )
)


def raised(x, n):
    if not x and n < 0:
        return None
    base = _real(x)
    if abs(n) != 1:
        base += f" ^ {abs(n)}"
    return f"(1 / ({base}))" if n < 0 else base


def expression(item, values):
    parts = []
    total = Q(0)
    for s, *powers in item["terms"]:
        term = [_real(s)]
        t = Q(s)
        for x, n in zip(values, powers, strict=True):
            if not n:
                continue
            factor = raised(x, n)
            if factor is None:
                return None
            term.append(factor)
            t *= x**n
        total += t
        parts.append(" * ".join(term))
    expr = "(" + " + ".join(parts) + ")"
    if item["reciprocal"]:
        return f"(1 / {expr})" if total else None
    return expr


def certificate(r):
    law = r["best"]
    check(law is not None, "Нет конечного решения для численной проверки")
    proof = RelationProof()
    p = read(r["input"])
    k, a = law["power"], law["exponent"]
    c = _real(law["point"])
    e = Q(law["error"])
    first = r["laws"][0] if r["laws"] else None
    claims = {}

    def add(s):
        claims[s] = None

    def record(row, terms, verdict=None):
        field = []
        for d, v, w in terms:
            if not w:
                continue
            m = expression(law["maps"][d.name], v)
            if m is None:
                check(verdict is not None and verdict["status"] == "pole")
                return
            field.append(f"({_real(w)} * {m})")
        kernel = "(" + " - ".join(raised(x, a) for x in row.axis) + ")"
        predicted = f"{c} * {kernel} * (" + (" + ".join(field) or "(0 : ℝ)") + ")"
        slack = e if verdict is None else p.tolerance
        l, h = (signed(x, k) for x in row.y)
        low, high = l - abs(l) * slack, h + abs(h) * slack
        if verdict is None or verdict["frozen"]:
            add(f"{_real(low)} ≤ {predicted} ∧ {predicted} ≤ {_real(high)}")
        elif Q(verdict["predicted"]) < low:
            add(f"{predicted} < {_real(low)}")
        else:
            add(f"{_real(high)} < {predicted}")

    for d in p.domains:
        for row in d.train:
            record(row, [(d, row.values, 1)])
        if first:
            for row in d.test:
                record(
                    row, [(d, row.values, 1)], first["transfer"]["rows"][d.name + "." + row.name]
                )
    if first and p.combined:
        for weights, trial in zip(
            product((-1, 0, 1), repeat=len(p.domains)), first["combined"], strict=True
        ):
            for row in p.combined:
                record(
                    row, zip(p.domains, row.values, weights, strict=True), trial["rows"][row.name]
                )
    if e:
        l = max(Q(v["lower"][1]) for v in law["maps"].values())
        h = min(Q(v["upper"][1]) for v in law["maps"].values())
        add(f"({_real(l)} - {_real(h)}) / ({_real(l)} + {_real(h)}) = {_real(e)}")
    if sep := r["separation"]:
        from .bridge_factor import table

        rows = table(p)
        degree = sep["degree"]
        ratio = _real(sep["ratio"])
        if sep["cycle"]:
            factors = " * ".join(
                f"({_real(rows[b][2])} / {_real(rows[a][3])})" for a, b in sep["cycle"]
            )
            add(f"{factors} = {ratio} ∧ 1 ≤ {ratio}")
            if degree == 2:
                (u, v), (w, z) = sep["cycle"]
                A, B, D, E = map(_real, (rows[u][3], rows[v][2], rows[w][3], rows[z][2]))
                proof.claim(
                    "∀ x y p q R : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ p → 0 ≤ q →\n"
                    f"  x*p ≤ R*{A} → {B} ≤ y*p → y*q ≤ R*{D} → {E} ≤ x*q → {ratio} ≤ R^2",
                    "intro x y p q R hx hy hp hq h1 h2 h3 h4\n"
                    f"  rw [show {ratio} = {B}*{E}/({A}*{D}) by norm_num]\n"
                    "  exact Bridge.rectangle hx hy hp hq (by norm_num) (by norm_num) "
                    "(by norm_num) (by norm_num) h1 h2 h3 h4",
                )
        for name, (_, _, l, h) in rows.items():
            x, y = map(_real, sep["powers"][name])
            add(f"{_real(l)} ^ {degree} ≤ {x} * {y} ∧ {x} * {y} ≤ {_real(h)} ^ {degree} * {ratio}")
    items = list(claims)
    for i in range(0, len(items), 4):
        proof.claim(" ∧\n  ".join("(" + x + ")" for x in items[i : i + 4]), "norm_num")
    header = (
        "-- Frozen predictions on rational data for the best map. Search and units are external.\n"
        "import PhysicsCAS.Bridge\n"
    )
    return (
        header
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
