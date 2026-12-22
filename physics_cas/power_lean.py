"""Formal spectral obstruction from compiled coefficients, plus calibration duals."""

from fractions import Fraction as Q

import sympy as sp

from . import repair_fit as lp
from .drive_models import check
from .power_models import q, read, z
from .power_rule_lean import decision
from .power_search import Fit, sample
from .power_structure import columns
from .relation_lean import RelationProof
from .response_lean import bind, poly
from .response_search import pair_names
from .synthesis_lean import _dual, _linear, _real

LEMMAS = tuple("Power." + k for k in ("modulus", "strip", "paired", "clear", "obstruction"))


def spectral(proof, a, b, mode, x, item):
    params, cols = columns(a, b, mode)
    size = item["count"]
    axes = (*params, z)
    i, j, k = item["rows"]
    exprs = [sp.Poly(v.subs(q, x), z) for v in cols]

    def cell(c, r):
        return poly(exprs[c].nth(r), params) if params else _real(exprs[c].nth(r))

    vecs = ["![" + ", ".join(cell(c, r) for r in range(size)) + "]" for c in range(3)]
    det = sp.Matrix([[f.nth(r) for f in exprs] for r in (i, j, k)]).det()
    sign = sp.sign(det.subs(dict.fromkeys(params, 0)))
    positive = poly(sign * det, params) if params else _real(sign * det)

    def minor(r, s):
        return f"({cell(1, r)}*{cell(2, s)}-{cell(1, s)}*{cell(2, r)})"

    value = f"{cell(0, i)}*{minor(j, k)}-{cell(0, j)}*{minor(i, k)}+{cell(0, k)}*{minor(i, j)}"
    zval = "z" + str(len(params))

    def at(m, f, start):
        sub = dict(zip(m.params, params[start : start + len(m.params)], strict=True))
        return poly(f.xreplace(sub).subs(q, x), axes).replace(" " + zval + "^", " (x r)^")

    n, d = at(a, a.channels[mode], 0), at(a, a.det, 0)
    m, e = at(b, b.channels[mode], len(a.params)), at(b, b.det, len(a.params))
    conditions = ["0 ≤ z" + key[1:] for key in item["nonnegative"]]
    names = ["p" + str(r) for r in range(len(conditions))]
    prefix = "∀ " + bind(len(params)) + " : ℝ, " if params else ""
    goal = (
        prefix
        + f"∀ (g h u v : ℝ) (x : Fin {size} → ℝ), "
        + " →\n  ".join(
            [
                *conditions,
                "g ≠ 0",
                "Function.Injective x",
                f"(∀ r, {d} ≠ 0)",
                f"(∀ r, {e} ≠ 0)",
                f"(∀ r, g*({n}/{d})+u = h*({m}/{e})+v)",
                "False",
            ]
        )
    )
    steps = [
        "intro " + bind(len(params)) + " g h u v x " + " ".join(names) + " hg hx hd he same",
        f"have pos : 0 < {positive} := by positivity",
        f"have hm : {value} ≠ 0 := by",
        f"  rw [show {value} = {_real(sign)} * {positive} by ring]",
        "  exact mul_ne_zero (by norm_num) pos.ne'",
        f"apply Power.obstruction (h := -h) (t := u-v) {' '.join(vecs)} {i} {j} {k} hm hg hx",
        "intro r",
        "have hr := Power.clear (hd r) (he r) (same r)",
        "simp [Power.poly, Fin.sum_univ_succ]",
        "linear_combination hr",
    ]
    proof.claim(goal, "\n  ".join(steps))


def conflicts(proof, fit, rec):
    if "cover" not in rec:
        return
    for rows, dual in fit.conflicts(rec["cover"]):
        w = lp.unpack(dual, len(rows))
        target = sum(v * rows[j][1] for j, v in w.items())
        check(target < 0)
        used = [f"{_linear(rows[i][0])} ≤ {_real(rows[i][1])}" for i in w]
        names = " ".join(f"h{i}" for i in range(len(used)))
        args = bind(len(fit.cal))
        proof.claim(
            f"∀ {args} : ℝ, " + " →\n  ".join([*used, "False"]),
            f"intro {args} {names}\n  apply (not_le.mpr (show {_real(target)} < 0 by norm_num))\n  "
            + _dual(list(w.values())),
        )


def certificate(r):
    p = read(r["input"])
    signals, _, _ = sample(p)
    proof = RelationProof()
    plan = r["plan"]
    for a, b, pair in pair_names(p.models):
        left, right = p.models[a], p.models[b]
        for mode, item in r["structure"][pair].items():
            if item["identity"]:
                params, _ = columns(left, right, mode)
                args = (q, z, *params)

                def factor(m, f, offset, params=params, args=args):
                    mapping = dict(
                        zip(m.params, params[offset : offset + len(m.params)], strict=True)
                    )
                    return poly(f.xreplace(mapping), args)

                a1, b1 = [factor(left, t, 0) for t in (left.channels[mode], left.det)]
                a2, b2 = [
                    factor(right, t, len(left.params)) for t in (right.channels[mode], right.det)
                ]
                proof.claim(f"∀ {bind(len(args))} : ℝ, {a1} * {b2} = {a2} * {b1}", "intros\n  ring")
            for val, rec in item["slices"].items():
                if rec["status"] == "separated":
                    spectral(proof, left, right, mode, Q(val), rec)
        if pair in r["contrasts"]:
            for side in (0, 1):
                decision(proof, p, pair, r["contrasts"][pair], side)
        if pair in plan["separated"]:
            fit = Fit(p, signals, [a, b], p.data, plan["selected"])
            conflicts(proof, fit, plan["trials"][plan["choice"]]["pairs"][pair])
    for field, data in (("training", p.data), ("validation", p.data | p.opened)):
        for name, rec in r.get(field, {}).items():
            conflicts(proof, Fit(p, signals, [name], data, ()), rec)
    return (
        "-- Frequency obstructions, signed contrasts, identities and calibration duals.\n"
        "-- Action compilation, LP box enclosures, coverage and selection are external.\n"
        "import PhysicsCAS.Power\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
