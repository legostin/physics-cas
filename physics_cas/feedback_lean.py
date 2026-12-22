"""Lean bounds on compiled intervention data and scalar return products."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .feedback_echo import span
from .feedback_models import check, read, unit
from .feedback_plan import paired
from .relation_lean import RelationProof
from .synthesis_lean import _real

LEMMAS = tuple(
    "Feedback." + s
    for s in ("common", "spectrum", "rotate", "echo", "loop", "stencil", "quadratic")
)


def matrix(proof, report):
    p = read(report["input"])

    def upper(rows, goal, weights, target):
        faces = []
        prices = []
        for i, w in weights.items():
            sign = 1 if w > 0 else -1
            r = rows[i]
            faces.append((tuple(sign * x for x in r.row), r.width + sign * r.residual))
            prices.append(abs(w))
        proof.bound(faces, goal, target, prices)

    if "conflict" in report["fit"]:
        weights = lp.unpack(report["fit"]["conflict"], len(p.data))
        v, t = lp.interval(p.data, weights)
        upper(p.data, (Q(0),) * len(p.ids), {i: -w for i, w in weights.items()}, t - v)
        proof.claim(f"{_real(t - v)} < 0", "norm_num")
        return
    for i, name in enumerate(p.names):
        goal = unit(len(p.ids), i)
        for sign, item in zip((-1, 1), report["entries"][name]["proof"], strict=True):
            upper(
                p.data,
                tuple(sign * v for v in goal),
                lp.unpack(item["dual"], len(p.data)),
                Q(item["bound"]),
            )
    if modes := report.get("modes"):
        n = len(p.fields)
        for mode in modes["rational"]:
            vector = list(map(Q, mode["coordinate"]))
            rate = Q(mode["rate"])
            facts = []
            for j in range(n):
                col = [Q(report["entries"][p.names[p.index(i, j)]]["range"][0]) for i in range(n)]
                lhs = " + ".join(
                    f"{_real(c)} * {_real(v)}" for c, v in zip(col, vector, strict=True)
                )
                facts.append(f"{lhs} = {_real(rate)} * {_real(vector[j])}")
            proof.claim(" ∧\n  ".join(facts), "norm_num")
    if plan := report["plan"]:
        best = plan["trials"][plan["index"]]
        rows = paired(p, [i for i, q in enumerate(p.probes) if q.name in best["selected"]])
        for j in p.edges:
            goal = unit(len(p.ids), j)
            item = best["spans"][p.names[j]]
            upper(
                rows,
                goal + tuple(-v for v in goal),
                lp.unpack(item["dual"], len(rows)),
                Q(item["bound"]),
            )


def echo(proof, report):
    spec = report["input"]
    result = report["echo"]
    dl, dh = map(_real, span(spec["diagonal"]))
    yl, yh = map(_real, span(spec["fourth"]))
    check(result["range"] is not None, "Для численного доказательства нужен допустимый интервал")
    if "spatial" in spec:
        entries = [
            (trial, row)
            for trial, row in zip(result["trials"], spec["spatial"]["samples"], strict=True)
            if trial["range"] is not None
        ]
    else:
        entries = [(None, None)]
    for trial, row in entries:
        start = f"∀ b c d y z : ℝ, y = b*c+d*d-z → {dl} ≤ d → d ≤ {dh} → {yl} ≤ y → y ≤ {yh} →"
        intro = "intro b c d y z he dl dh yl yh"
        terms = ["yl + zl + q.1", "yh + zh + q.2"]
        k = Q(0)
        if trial is None:
            lo, hi = map(_real, span(spec["curvature"]))
            condition = f"{lo} ≤ z → z ≤ {hi} →"
            intro += " zl zh"
            limits = result["range"]
        else:
            _, m, p, w = row
            ml, mh = map(_real, span([m, w]))
            pl, ph = map(_real, span([p, w]))
            a, k, g = map(Q, trial["weights"])
            r = _real(Q(trial["remainder"]))
            pred = f"({_real(a)} * m + {_real(k)} * d + {_real(g)} * p)"
            condition = f"""∀ m p : ℝ, {ml} ≤ m → m ≤ {mh} → {pl} ≤ p → p ≤ {ph} →
  {pred} - {r} ≤ z → z ≤ {pred} + {r} →"""
            intro += " m p ml mh pl ph zl zh"
            for v, left, right in [(a, "ml", "mh"), (g, "pl", "ph")]:
                if v:
                    terms[0] += f" + {_real(abs(v))} * " + (left if v > 0 else right)
                    terms[1] += f" + {_real(abs(v))} * " + (right if v > 0 else left)
            limits = trial["range"]
        lo, hi = (_real(Q(x)) for x in limits)
        proof.claim(
            f"{start}\n  {condition}\n  {lo} ≤ b*c ∧ b*c ≤ {hi}",
            f"""{intro}
  have q := Feedback.quadratic (k := {_real(k)}) dl dh
  norm_num [min_def, max_def] at q
  rw [Feedback.echo he]
  constructor
  · linear_combination {terms[0]}
  · linear_combination {terms[1]}""",
        )
    l, h = map(Q, result["range"])
    if l > 0:
        proof.claim(f"0 < {_real(l)}", "norm_num")
    elif h < 0:
        proof.claim(f"{_real(h)} < 0", "norm_num")


def certificate(report):
    proof = RelationProof()
    if "echo" in report:
        echo(proof, report)
    else:
        matrix(proof, report)
    return (
        "-- Matrix projections and chosen portfolio bounds, or corrected echo bounds.\n"
        "-- Python checks compilation, graph witnesses, portfolio coverage and time tails.\n"
        "import PhysicsCAS.Feedback\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
