"""Certify the compiled fits, coefficient limits and held-out comparisons."""

from fractions import Fraction as Q

from .relation_lean import RelationProof
from .repair_fit import interval, restrict, unpack
from .repair_models import read
from .synthesis_lean import _real

LEMMAS = tuple(
    "Repair." + name for name in ("potential", "derivative", "unique", "compatibility", "shift")
)


def certificate(result):
    proof = compiled(read(result["input"]), result)
    return (
        "-- Compiled bands, coefficient bounds, predictions and joint tests.\n"
        "-- The library, minimal supports and metric extraction are checked externally.\n"
        "import PhysicsCAS.Repair\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )


def compiled(p, result, *, exclusions=False, contrasts=()):
    proof = RelationProof()
    facts = {}
    seen = set()

    def claim(s):
        facts[s] = None

    def bound(rows, ids, w, goal, limit):
        faces = []
        weights = []
        for i, c in sorted(w.items()):
            r = rows[i]
            sign = 1 if c > 0 else -1
            faces.append((tuple(sign * r.row[j] for j in ids), sign * r.residual + r.width))
            weights.append(abs(c))
        key = (tuple(faces), goal, limit)
        if key not in seen:
            seen.add(key)
            proof.bound(faces, goal, limit, weights)

    def conflict(rows, ids, raw):
        w = unpack(raw, len(rows))
        v, t = interval(rows, w)
        if ids:
            bound(rows, ids, {i: -c for i, c in w.items()}, (Q(0),) * len(ids), t - v)
        else:
            v = next(abs(r.residual) - r.width for r in rows if abs(r.residual) > r.width)
            t = Q(0)
        claim(f"{_real(t - v)} < 0")

    def evaluate(r, ids, point):
        return (
            " + ".join(
                f"{_real(a)} * {_real(b)}"
                for a, b in zip(restrict(r.row, ids), point, strict=True)
                if a
            )
            or "(0 : ℝ)"
        )

    def feasible(rows, ids, fit):
        point = tuple(map(Q, fit["point"]))
        for r in rows:
            x = evaluate(r, ids, point)
            if r.width:
                w = r.width * Q(fit["scale"])
                claim(f"{_real(r.residual - w)} ≤ {x} ∧ {x} ≤ {_real(r.residual + w)}")
            else:
                claim(f"{x} = {_real(r.residual)}")

    if "conflict" in result["initial"]:
        conflict(p.train, (), result["initial"]["conflict"])
    for rows, ids, raw in contrasts:
        conflict(rows, ids, raw)
    if exclusions:
        for index, w in result["forced"].items():
            conflict(p.train, [i for i in range(len(p.terms)) if i != int(index)], w)
        for item in result["conflicts"]:
            if item["ids"]:
                conflict(p.train, item["ids"], item["weights"])
    for m in result["models"]:
        ids = m["ids"]
        feasible(p.train, ids, m["training"])
        for j, item in enumerate(m["coefficients"]):
            for sign, edge in zip((-1, 1), item["proof"], strict=True):
                goal = tuple(Q(sign * int(i == j)) for i in range(len(ids)))
                bound(p.train, ids, unpack(edge["dual"], len(p.train)), goal, Q(edge["bound"]))
        for r, pred in zip(p.test, m["predictions"], strict=True):
            point = tuple(map(Q, m["training"]["point"]))
            x = evaluate(r, ids, point)
            y = Q(pred["frozen"]) - r.fixed
            claim(f"{x} = {_real(y)}")
            if r.y is None:
                continue
            lo, hi = r.residual - r.width, r.residual + r.width
            if pred["hits"]:
                claim(f"{_real(lo)} ≤ {_real(y)} ∧ {_real(y)} ≤ {_real(hi)}")
            elif y < lo:
                claim(f"{_real(y)} < {_real(lo)}")
            else:
                claim(f"{_real(hi)} < {_real(y)}")
        joint = m["joint"]
        if joint:
            rows = p.train + tuple(r for r in p.test if r.y is not None)
            if "conflict" in joint:
                conflict(rows, ids, joint["conflict"])
            else:
                feasible(rows, ids, joint)
    items = list(facts)
    for i in range(0, len(items), 4):
        proof.claim(" ∧\n  ".join("(" + s + ")" for s in items[i : i + 4]), "norm_num")
    return proof
