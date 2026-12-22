"""Certify transverse error floors and the limiting pulse contrasts."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .contrast import dot
from .drive_fit import groups, response
from .drive_models import check, read
from .drive_rank import directions, equalize, matrix
from .relation_lean import RelationProof
from .synthesis_lean import _linear, _real

LEMMAS = tuple(
    "Drive." + n for n in ("variation", "transverse", "residual", "schur", "swap", "two_choices")
)


def linear(w, orientation=1):
    terms = []
    for i, v in sorted(w.items()):
        k = 2 if orientation * v > 0 else 1
        terms.append(f"{_real(abs(v))} * (abs_le.mp h{i}).{k}")
    return " + ".join(terms)


def symbols(indices):
    return " ".join(f"z{i}" for i in indices)


def transverse(proof, p, rank):
    if not rank or not Q(rank["lower"]):
        return
    item = rank["trials"][rank["best"]]
    d = next(v for v in p.devices if v.label == item["run"])
    w = tuple(map(Q, item["transverse"]))
    check(w in directions(d))
    rows = matrix(*equalize(p, d), w)
    n = len(rows[0])
    norm = "(" + " + ".join(f"|z{i}|" for i in range(n)) + ")"
    weights = [lp.unpack(a["dual"], len(rows)) for a in item["bounds"]]
    ids = sorted(set().union(*weights))
    variables = symbols(range(n))
    goal = f"∀ {variables} e : ℝ, 0 < {norm} →\n  "
    restrictions = []
    setup = []
    for i in ids:
        if n == 4:
            bounds = " ∧ ".join(f"|{_real(x)} - x{j}| ≤ e" for j, x in enumerate(rows[i]))
            restrictions.append("(∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ " + bounds + ")")
            setup += [
                f"have h{i} : |{_linear(rows[i])}| ≤ e * {norm} := by",
                f"  obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r{i}",
                "  simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d",
            ]
        else:
            restrictions.append(f"|{_linear(rows[i])}| ≤ e * {norm}")
    lower = Q(rank["lower"])
    goal += " →\n  ".join([*restrictions, f"{_real(lower)} ≤ e"])
    prefix = "r" if n == 4 else "h"
    steps = [f"intro {variables} e hn " + " ".join(f"{prefix}{i}" for i in ids), *setup]
    for j, w in enumerate(weights):
        steps += [
            f"have c{j} : |z{j}| ≤ {_real(sum(map(abs, w.values())))} * (e * {norm}) := by",
            "  apply abs_le.mpr",
            "  constructor",
        ]
        for orientation in (-1, 1):
            steps.append("  · linear_combination " + linear(w, orientation))
    steps += [
        "apply le_of_mul_le_mul_right _ hn",
        "linear_combination " + " + ".join(f"{_real(lower)} * c{j}" for j in range(n)),
    ]
    proof.claim(goal, "\n  ".join(steps))


def contrast(proof, p, blocks, left, right, devices, item):
    w = lp.unpack(item["dual"], sum(len(blocks[left][d.label]) for d in devices))
    n = p.samples
    lhs = [v for d in devices for v in blocks[left][d.label]]
    if right is None:
        rows = lhs
        targets = [x for d in devices for x in p.data[d.label]]
        starts = [0]
        div = 1
    else:
        rhs = [v for d in devices for v in blocks[right][d.label]]
        rows = [a + tuple(-v for v in b) for a, b in zip(lhs, rhs, strict=True)]
        targets = [Q(0)] * len(rows)
        starts = [0, n]
        div = 2
    distance = Q(item["distance"])
    if distance:
        check(sum(map(abs, w.values())) == 1)
        used = sorted(w)
        ids = sorted({j for i in used for j, x in enumerate(rows[i]) if x} | set(starts))
        conditions = [f"{_real(p.strength)} ≤ z{i}" for i in starts]
        conditions += [f"|({_linear(rows[i])}) - {_real(targets[i])}| ≤ {div} * e" for i in used]
        title = f"∀ {symbols(ids)} e : ℝ,\n  "
        title += " →\n  ".join([*conditions, f"{_real(distance / div)} ≤ e"])
        names = [f"p{i}" for i in starts] + [f"h{i}" for i in used]
        terms = [linear({i: w[i] / div for i in used})]
        for j in starts:
            scale = sum(w[i] * rows[i][j] for i in used) / div
            if scale:
                terms.append(f"{_real(scale)} * p{j}")
        proof.claim(
            title,
            "intro "
            + symbols(ids)
            + " e "
            + " ".join(names)
            + "\n  linear_combination "
            + " + ".join(terms),
        )
    # Show attainment, including the zero-gap case.
    x = list(map(Q, item["pulses"][left]))
    if right is not None:
        x.extend(map(Q, item["pulses"][right]))
    check(all(x[i] >= p.strength for i in starts))
    facts = [f"{_real(p.strength)} ≤ {_real(x[i])}" for i in starts]
    for row, y in zip(rows, targets, strict=True):
        expr = (
            " + ".join(f"{_real(a)} * {_real(t)}" for a, t in zip(row, x, strict=True) if a and t)
            or "(0 : ℝ)"
        )
        check(abs(dot(row, x) - y) <= distance)
        facts.append(f"|({expr}) - {_real(y)}| ≤ {_real(distance)}")
    for i in range(0, len(facts), 5):
        proof.claim(" ∧\n  ".join(facts[i : i + 5]), "norm_num [abs_le]")


def certificate(report):
    p = read(report["input"])
    proof = RelationProof()
    transverse(proof, p, report["visible"])
    blocks = {
        m.name: {d.label: response(p, m.moments(p.samples), d) for d in p.devices} for m in p.models
    }
    if plan := report["plan"]:
        by_label = {d.label: d for d in p.devices}
        for pair in plan["trials"][plan["index"]]["pairs"]:
            item = plan["proofs"][pair["active"]]
            devices = [by_label[k] for k in item["devices"]]
            contrast(proof, p, blocks, item["left"], item["right"], devices, item)
    observed = groups([d for d in p.devices if d.label in p.data])
    for name, model in report["fits"].items():
        for g, item in model["groups"].items():
            contrast(proof, p, blocks, name, None, observed[g], item)
    return (
        "-- Certified thresholds for compiled responses. Candidate synthesis,\n"
        "-- detector equalization and the search over portfolios are checked in Python.\n"
        "import PhysicsCAS.Drive\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
