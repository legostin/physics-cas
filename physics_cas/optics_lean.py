"""Generate Lean refutations from signed interval products after compilation."""

from fractions import Fraction as Q
from math import prod

from .optics import cases, joint
from .optics_models import check, read
from .products import Log, primitive
from .relation_lean import RelationProof
from .synthesis_lean import _linear

LEMMAS = tuple(
    "Optics." + k
    for k in (
        "axial",
        "reduce",
        "realize",
        "reflect",
        "paired",
        "gap",
        "exponents",
        "rigidity",
        "Bound.join",
        "Bound.repeatRow",
        "impossible",
    )
)


class Proof(RelationProof):
    def __init__(self):
        super().__init__()
        self.rules = {}
        self.cuts = set()

    def rule(self, directions):
        if directions in self.rules:
            return self.rules[directions]
        name = "rule" + str(len(self.rules))
        self.rules[directions] = name
        c = " ".join("c" + str(i) for i in range(len(directions)))
        z = " ".join("z" + str(i) for i in range(len(directions[0][0])))
        hs = " ".join("h" + str(i) for i in range(len(directions)))
        terms = []
        product = []
        chain = ""
        for i, (row, w) in enumerate(directions):
            terms.append(f"Optics.Bound ({_linear(row)}) c{i}")
            product.append(f"c{i}^{w}" if w != 1 else f"c{i}")
            term = f"(h{i}.repeatRow {w})" if w != 1 else f"h{i}"
            chain = f"({chain}.join {term})" if chain else term
        statement = " →\n    ".join(terms + ["False"])
        self.blocks.append(
            f"private theorem {name} ({c} : ℚ) (gap : {' * '.join(product)} < 1) :\n"
            f"    ∀ {z} : ℝ, {statement} := by\n  intro {z} {hs}\n"
            f"  exact Optics.impossible {chain} (by ring) gap"
        )
        return name

    def conflict(self, rows, record):
        w = record["conflict"]
        used = [r for r in rows if r.name in w]
        check(used and len(used) == len(w))
        coeffs = primitive([Q(w[r.name]) for r in used])
        directions = tuple(
            (tuple(v if k > 0 else -v for v in r.row), abs(k))
            for r, k in zip(used, coeffs, strict=True)
        )
        values = tuple(r.hi if k > 0 else 1 / r.lo for r, k in zip(used, coeffs, strict=True))
        key = directions, values
        if key in self.cuts:
            return
        self.cuts.add(key)
        check(
            Log.parse(record["product"]) < 0
            and prod(q ** abs(k) for q, k in zip(values, coeffs, strict=True)) < 1
        )
        rule = self.rule(directions)
        args = " ".join(f"({q})" for q in values)
        terms = [
            f"Optics.Bound ({_linear(d)}) ({q})"
            for (d, _), q in zip(directions, values, strict=True)
        ]
        z = " ".join("z" + str(i) for i in range(len(used[0].row)))
        self.claim(
            f"∀ {z} : ℝ, " + " →\n  ".join(terms + ["False"]), f"exact {rule} {args} (by norm_num)"
        )


def certificate(report):
    p = read(report["input"])
    proof = Proof()
    if p.discovery and "rigidity" in p.discovery:
        d = p.discovery
        for i, j, m in d["rigidity"]["forced"]:
            q = d["rules"][i]["upper"]
            s = d["rules"][j]["lower"]
            goal = f"({q} : ℚ)^{m} < ({s} : ℚ)"
            if goal not in proof.checked:
                proof.claim(goal, "norm_num")
                proof.checked.add(goal)
    for key in ("training", "validation"):
        if key not in report:
            continue
        options = cases(p, key == "validation")
        for name, physics in report[key]["models"].items():
            model = p.models[name]
            for item in physics["branches"]:
                if item["status"] == "excluded":
                    proof.conflict(model.rows(options[item["index"]]), item)
    for pair, value in report["plan"]["pairs"].items():
        if value["status"] == "separated":
            for item in value["branches"]:
                rows = joint(p, *pair.split("|"), *item["indices"], report["plan"]["selected"])
                proof.conflict(rows, item)
    check(proof.claims, "Для Lean нужен хотя бы один исключённый вариант")
    return finish(proof)


def example(rows, values):
    """Check an explicit rational example on the inner bands after squaring."""
    proof = Proof()
    for row in rows:
        terms = []
        for x, w in zip(values, row.row, strict=True):
            check(x > 0 and (2 * Q(w)).denominator == 1)
            if w:
                term = x if w > 0 else 1 / x
                terms.append(f"({term} : ℚ)^{int(2 * abs(w))}")
        expr = " * ".join(terms) or "(1 : ℚ)"
        proof.claim(f"({row.lo} : ℚ)^2 ≤ {expr} ∧ {expr} ≤ ({row.hi} : ℚ)^2", "norm_num")
    return finish(proof)


def finish(proof):
    return (
        "-- Refutations of compiled log inequalities by exact products.\n"
        "-- The input translation, sign coverage and compatible fits are external.\n"
        "import PhysicsCAS.Optics\nset_option exponentiation.threshold 4096\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
