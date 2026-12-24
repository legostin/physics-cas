"""Lean proofs for compiled contrasts, query bounds and curvature comparisons."""

from fractions import Fraction as Q

from . import repair_fit as lp
from . import resilient
from .relation_lean import RelationProof
from .resilient_fit import constraints, objective
from .resilient_models import check, read
from .synthesis_lean import _real

LEMMAS = tuple(
    "Resilient." + k
    for k in (
        "overlap",
        "hide",
        "expose",
        "branch",
        "critical",
        "deceleration",
        "crossing",
        "secants",
        "derivativeRatio",
        "slopeBound",
    )
)


def affine(proof, r):
    p = read(r["input"])
    seen = set()

    def record(ids, nodes, plan):
        goal = objective(p, ids)
        for node in nodes:
            rows = [row for _, row in constraints(p, ids, node["ignored"], plan)]

            def upper(w, sign, bound, rows=rows):
                w = dict(sorted(w.items()))
                keep = tuple((rows[j], c) for j, c in w.items())
                target = tuple(sign * v for v in goal)
                if (keep, target, bound) in seen:
                    return
                seen.add((keep, target, bound))
                if target:
                    proof.upper(rows, target, w, bound)
                if not sign:
                    proof.claim(f"{_real(bound)} < 0", "norm_num")

            if "conflict" in node["fit"]:
                w = lp.unpack(node["fit"]["conflict"], len(rows))
                center, width = lp.interval(rows, w)
                upper({j: -v for j, v in w.items()}, 0, width - center)
            if "bounds" in node:
                for s, edge in zip((-1, 1), node["bounds"], strict=True):
                    if edge:
                        upper(lp.unpack(edge["dual"], len(rows)), s, Q(edge["bound"]))
                        if plan and Q(edge["bound"]) <= p.tolerance:
                            proof.claim(
                                f"{_real(edge['bound'])} ≤ {_real(p.tolerance)}", "norm_num"
                            )

    for trial in r["trials"]:
        record((trial["ids"],), trial["nodes"], ())
    plan = r.get("plan", {})
    for pair in plan.get("proof", []):
        indices = [r["menu"].index(k) for k in plan["selected"]]
        record(pair["supports"], pair["nodes"], indices)


def curves(proof, r):
    seen = set()
    data = {name: (l, h) for name, g, x, l, h in r["input"]["curve"]}
    for record in (
        r,
        r.get("boundary", {}).get("lower", {}),
        r.get("boundary", {}).get("upper", {}),
    ):
        for part in record.get("proof", []):
            i, j, h = part["triple"]
            l, u, v = map(_real, (data[i][0], data[j][1], data[h][0]))
            gap, d, m = map(_real, (part["gap"], part["time"], part["slope"]))
            checks = [f"{gap} < 0", f"0 < {d}", f"{m} * {d} = {gap}"]
            for t in map(_real, part["fraction"]):
                checks.append(f"{u}-{l}-{t}*({v}-{l}) ≤ {gap}")
            statement = " ∧\n    ".join(checks)
            if statement not in seen:
                seen.add(statement)
                proof.claim(statement, "norm_num")
        for name, band in data.items():
            if name not in record.get("values", {}):
                continue
            values = record["values"][name]
            a, b = map(_real, values)
            l, u = map(_real, band)
            proof.claim(f"{l} ≤ {a} ∧ {a} ≤ {b} ∧ {b} ≤ {u}", "norm_num")


def certificate(report):
    resilient.audit(report)
    proof = RelationProof()
    if report["objective"] == "slope":
        curves(proof, report)
    else:
        affine(proof, report)
    check(0 < len(proof.claims) <= 400, "Для Lean нужно от 1 до 400 отдельных сравнений")
    return (
        "-- Compiled bounds. Branch coverage and numerical enclosures are external.\n"
        "import PhysicsCAS.Resilient\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
