"""Certify compiled inner sample brackets and linear outer contradictions."""

from fractions import Fraction as Q

from . import cone
from .implicit import prepare
from .implicit_boxes import coarse, compile_box
from .implicit_models import check
from .relation_lean import RelationProof

LEMMAS = tuple(
    "Implicit." + k
    for k in (
        "normalize",
        "cut",
        "monotone",
        "crossing",
        "shared",
        "calibrated",
        "corners",
        "incompatible",
        "reaches",
        "exponents",
        "simple",
        "tail",
    )
)


def finish(proof):
    return (
        "-- Sample brackets and contradictions on compiled monomial bounds.\n"
        "-- Library coverage, input compilation and forecast subdivision are external.\n"
        "import PhysicsCAS.Implicit\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )


def conflict(proof, model, boxes):
    faces = []
    for box in boxes:
        row = coarse(*model.powers, box)
        faces.extend((row.lower[0], tuple(-v for v in row.upper[0])))
    cols = tuple(zip(*faces, strict=True))
    bounds = (Q(1), Q(-1)) * len(boxes)
    result = cone.maximize(cols, bounds, (0, 0))
    if not result.feasible:
        proof.infeasible(cols, bounds, result.prices)
        proof.claim(f"({result.value} : ℝ) < 0", "norm_num")
        return True
    return False


def brackets(proof, model, point, boxes, pieces):
    a, b = map(Q, (point["coefficients"][0], point["coefficients"][-1]))
    if len(model.rhs) == 1:
        a, b = a / 2, b / 2
    for box in boxes:
        _, inner = compile_box(*model.powers, box, pieces)

        def evaluate(pair):
            return a * pair[0] + b * pair[1]

        l, r = min(inner.lower, key=evaluate), max(inner.upper, key=evaluate)
        check(evaluate(l) <= 1 <= evaluate(r))
        goal = f"({a} : ℚ)*({l[0]}) + ({b})*({l[1]}) ≤ 1 ∧ 1 ≤ ({a} : ℚ)*({r[0]}) + ({b})*({r[1]})"
        if goal not in proof.checked:
            proof.claim(goal, "norm_num")
            proof.checked.add(goal)


def physical(proof, p, report):
    from .tube_lean import positive
    from .tube_models import Y, density, profile

    m = report["mixture"]
    g = Q(m["point"]["gain"])
    a = Q(m["point"]["electric_fraction"])
    d = density(profile(list(map(Q, report["geometry"]["fit"]))))
    positive(proof, d**2 - 4 * a * (1 - a) * d.subs(Y, 0) ** 2)
    rows = p.train
    if m.get("control", {}).get("frozen") == "witness":
        rows = rows | p.opened
    for k, row in rows.items():
        w = Q(report["geometry"]["witness_w"][k])
        lo, hi = row[-1].lo, row[-1].hi
        if a < Q(1, 2):
            hi = min(hi, g * w / (2 * a))
            zone = f"2*({a} : ℚ)*({hi}) ≤ ({g})*({w})"
        else:
            lo = max(lo, g * w / (2 * a))
            zone = f"({g} : ℚ)*({w}) ≤ 2*({a})*({lo})"
        f = f"(1-({a} : ℚ))*({g})+({a})/({g})"

        def value(v, f=f, w=w):
            return f"({f}*({v})^2-({w})*({v}))"

        v, u = (lo, hi) if a < Q(1, 2) else (hi, lo)
        proof.claim(f"{zone} ∧ ({lo} : ℚ) ≤ ({hi}) ∧ {value(u)} ≤ 0 ∧ 0 ≤ {value(v)}", "norm_num")


def certificate(report):
    p, _ = prepare(report["input"])
    proof = RelationProof()
    combined = p.train | p.opened
    for i, model in enumerate(p.library):
        key = str(i)
        if key not in report["models"]:
            continue
        training = report["models"][key]["training"]
        if "point" in training:
            brackets(proof, model, training["point"], p.train.values(), p.pieces)
        if not p.opened:
            continue
        result = report["validation"]["models"][key]
        joint = result["joint"]
        if "point" in joint:
            brackets(proof, model, joint["point"], combined.values(), p.pieces)
        if result["frozen"] == "witness":
            brackets(proof, model, training["point"], p.opened.values(), p.pieces)
        if "conflict" in joint:
            rows = [combined[k] for k in joint["conflict"]["rows"]]
            if not conflict(proof, model, rows):
                raise ValueError("Для этого конфликта недостаточно линейной проверки")
    if report.get("mixture", {}).get("status") == "witness":
        physical(proof, p, report)
    return finish(proof)
