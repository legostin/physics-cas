"""Lean checks for tight physical bounds on the prior and selected portfolio."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .relation_lean import RelationProof
from .resolve_bounds import linearized
from .resolve_models import joint_rows, paired, read
from .synthesis_lean import _linear, _real

LEMMAS = tuple(
    "Resolve." + n
    for n in (
        "common",
        "ratio",
        "indistinguishable",
        "identify",
        "conformal",
        "invariant",
        "universal",
        "lunar",
    )
)


def evaluate(row, x):
    return (
        " + ".join(f"{_real(a)} * {_real(v)}" for a, v in zip(row, x, strict=True) if a and v)
        or "(0 : ℝ)"
    )


def certificate(report):
    p = read(report["input"])
    proof = RelationProof()
    facts = {}
    seen = set()
    laws = set()
    channels = {r.name: (r.row, r.fixed) for r in p.data}
    channels.update({q.name: (q.form.row, q.form.offset) for q in p.probes})

    def structure(s):
        z = " ".join(f"z{i}" for i in range(len(p.names)))
        for f in [
            *s["identities"],
            *s["observables"],
            *(s["numerators"][k] for k in sorted(s["numerators"])),
        ]:
            row = tuple(Q(f["coefficients"].get(k, 0)) for k in p.names)
            left = f"{_linear(row)} + {_real(Q(f['constant']))}"
            terms = [_real(Q(f["bias"]))]
            for name, value in sorted(f["weights"].items()):
                a, b = channels[name]
                terms.append(f"{_real(Q(value))} * ({_linear(a)} + {_real(b)})")
            eq = f"∀ {z} : ℝ, {left} = " + " + ".join(terms)
            if eq not in laws:
                laws.add(eq)
                proof.claim(eq, f"intro {z}\n  ring")

    def bound(rows, w, obj, limit):
        faces = []
        prices = []
        for j, v in sorted(w.items()):
            r = rows[j]
            sign = 1 if v > 0 else -1
            faces.append((tuple(sign * a for a in r.row), sign * r.residual + r.width))
            prices.append(abs(v))
        key = (tuple(faces), obj, limit)
        if key not in seen:
            seen.add(key)
            proof.bound(faces, obj, limit, prices)

    def point(rows, x):
        for r in rows:
            expr = evaluate(r.row, x)
            if r.width:
                facts[
                    f"{_real(r.residual - r.width)} ≤ {expr} ∧ {expr} ≤ {_real(r.residual + r.width)}"
                ] = None
            else:
                facts[f"{expr} = {_real(r.residual)}"] = None

    def region(rows, goal, domain):
        if domain["range"] is None:
            d = tuple(map(Q, domain["ray"]))
            for r in rows:
                facts[f"{evaluate(r.row, d)} = 0"] = None
            facts[f"{evaluate(goal.top.row, d)} = 1"] = None
            facts[f"{evaluate(goal.bottom.row, d)} = 0"] = None
            return
        for sign, e in zip((-1, 1), domain["edges"], strict=True):
            obj, limit = linearized(goal, sign, sign * Q(e["value"]))
            bound(rows, lp.unpack(e["dual"], len(rows)), obj, limit)
            x = tuple(map(Q, e["point"]))
            point(rows, x)
            facts[f"{evaluate(obj, x)} = {_real(limit)}"] = None

    structure(report["structure"])

    def feasible(rows, fit):
        if "conflict" in fit:
            w = lp.unpack(fit["conflict"], len(rows))
            v, t = lp.interval(rows, w)
            bound(rows, {i: -x for i, x in w.items()}, (Q(0),) * len(p.names), t - v)
            facts[f"{_real(t - v)} < 0"] = None
        else:
            point(rows, tuple(map(Q, fit["point"])))

    feasible(p.data, report["fit"])
    if "joint" in report:
        feasible(joint_rows(p), report["joint"])
    for name, r in sorted(report["effects"].items()):
        goal = p.effects[name]
        lower = r["denominator"]["proof"][0]
        if lower is not None:
            bound(
                p.data,
                lp.unpack(lower["dual"], len(p.data)),
                tuple(-x for x in goal.bottom.row),
                Q(lower["bound"]),
            )
        facts[f"0 < {_real(Q(r['denominator']['range'][0]))}"] = None
        region(p.data, goal, r["prior"])
        if r["null"] is not None:
            x = tuple(map(Q, r["null"]))
            point(p.data, x)
            facts[f"{evaluate(goal.top.row, x)} = {_real(-goal.top.offset)}"] = None
        if d := r["design"]:
            structure(d["structure"])
            ids = tuple(i for i, q in enumerate(p.probes) if q.name in d["selected"])
            region(paired(p, goal, ids), goal.pad(), d["trials"][d["index"]]["domain"])
    items = list(facts)
    for i in range(0, len(items), 4):
        proof.claim(" ∧\n  ".join("(" + s + ")" for s in items[i : i + 4]), "norm_num")
    return (
        "-- Compiled extremal inequalities and attaining points for the prior and chosen plans.\n"
        "-- Translation to rows and coverage of other portfolios are checked in Python.\n"
        "import PhysicsCAS.Resolve\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
