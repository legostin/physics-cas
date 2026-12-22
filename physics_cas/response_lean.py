"""Generate polynomial and inequality certificates without parsing report strings as code."""

from fractions import Fraction as Q

import sympy as sp

from . import repair_fit as lp
from .drive_models import check
from .relation_lean import RelationProof
from .response_extend import faces
from .response_fit import Region
from .response_models import q, read, z
from .response_search import available, constraint, difference, pair_names, roots
from .synthesis_lean import _dual, _real
from .waves_lean import conflict

LEMMAS = tuple("Response." + n for n in ("window", "equal", "product", "cone", "detune", "slope"))


def poly(f, variables):
    terms = []
    for powers, c in sp.Poly(f, *variables, domain=sp.QQ).terms():
        terms.append(" * ".join([_real(c), *[f"z{i}^{d}" for i, d in enumerate(powers) if d]]))
    return "(" + " + ".join(terms) + ")"


def bind(n):
    return " ".join(f"z{j}" for j in range(n))


def exclude(proof, region, rec):
    if "conflict" in rec["fit"]:
        if region.vars:
            conflict(proof, region.rows, rec["fit"]["conflict"])
        else:
            row = next(r for r in region.rows if abs(r.residual) > r.width)
            proof.claim(f"{_real(row.width)} < |{_real(row.residual)}|", "norm_num [abs_of_neg]")


def structural(proof, left, right, pair, lines):
    region, f, D, E = difference(left, right)
    variables = (q, z, *region.a, *region.b)

    def text(x):
        return poly(x, variables)

    a, b = region.rename(left.top, 0), region.rename(right.top, 1)
    proof.claim(
        f"∀ {bind(len(variables))} : ℝ, {text(a)}*{text(E)}-{text(b)}*{text(D)} = {text(f)}",
        "intros\n  ring",
    )

    def test(line, j, record):
        if record["status"] == "impossible":
            exclude(proof, constraint(left, right, line, j)[0], record)
        elif record["status"] in ("identity", "witness"):
            args = [Q(v) for seq in record["point"] for v in seq]
            sub = dict(zip(region.a + region.b, args, strict=True))
            if line is not None:
                sub[z] = line
            v = (q, z)
            if not j:
                lhs = f"{poly(a.subs(sub), v)}*{poly(E.subs(sub), v)}-{poly(b.subs(sub), v)}*{poly(D.subs(sub), v)}"
            else:
                lhs = poly(sp.diff(f, z, j).subs(sub), v)
            proof.claim(f"∀ z0 z1 : ℝ, {lhs} = 0", "intros\n  ring")

    if f and not region.vars:
        for expr, _ in roots(f, D, E):
            # Substitute and clear each side separately, retaining the products.
            vals = [sp.together(v.subs(z, expr)).as_numer_denom() for v in (a, E, b, D)]
            x, y, r, s = [poly(v, (q,)) for v in (vals[0][0], vals[1][0], vals[2][0], vals[3][0])]
            u, v, h, t = [poly(v[1], (q,)) for v in vals]
            proof.claim(f"∀ z0 : ℝ, {x}*{y}*{h}*{t} = {r}*{s}*{u}*{v}", "intro z0\n  ring")
    test(None, 0, pair["global"])
    for name, records in pair["lines"].items():
        for j, record in records.items():
            test(lines[name], int(j), record)


def unbounded(proof, m, signals, item):
    trial = item["trials"][-1]
    positive = trial["nonnegative"]
    targets = {key: tuple(map(Q, v)) for key, v in sorted(item["targets"].items())}
    args = bind(len(m.params))
    conditions = [f"0 ≤ z{i}" for i in positive]
    headers = [f"h{i}" for i in range(len(positive))]
    splits = []
    for j, (key, (lo, hi)) in enumerate(targets.items()):
        r = signals[key]
        n, d = poly(r.top, m.params), poly(r.bottom, m.params)
        conditions.extend([f"{d} ≠ 0", f"{_real(lo)} ≤ {n}/{d}", f"{n}/{d} ≤ {_real(hi)}"])
        headers.extend([f"d{j}", f"l{j}", f"u{j}"])
        k = len(positive) + 3 * j
        pattern = f"⟨h{k},h{k + 1},h{k + 2}⟩"
        splits.append(f"all_goals rcases Response.window d{j} l{j} u{j} with {pattern} | {pattern}")
    steps = ["intro " + args + " " + " ".join(headers), *splits]
    for branch in trial["branches"]:
        rows = faces(m, signals, targets, positive, branch["signs"])
        w = lp.unpack(branch["dual"], len(rows))
        limit = sum(v * rows[i][1] for i, v in w.items())
        check(limit < 0)
        steps.append(
            f"· apply (not_le.mpr (show {_real(limit)} < 0 by norm_num))\n    "
            + _dual([w.get(i, Q(0)) for i in range(len(rows))])
        )
    proof.claim(f"∀ {args} : ℝ, " + " →\n  ".join([*conditions, "False"]), "\n  ".join(steps))


def certificate(r):
    p = read(r["input"])
    samples, _ = available(p)
    proof = RelationProof()
    plan = r["plan"]
    for a, b, name in pair_names(p.models):
        left, right = p.models[a], p.models[b]
        structural(proof, left, right, r["structure"][name], p.lines)
        if name not in plan["separated"]:
            continue
        region = Region(left, right)
        region.constrain(samples[a], p.data, 0)
        region.constrain(samples[b], p.data, 1)
        for key in plan["selected"]:
            region.common(key, samples[a][key], samples[b][key])
        exclude(proof, region, plan["trials"][plan["choice"]]["pairs"][name])
        item = r["extension"].get(name)
        if item and item["status"] == "excluded":
            key = item["candidate"]
            unbounded(proof, p.models[key], samples[key], item)
    for name, m in p.models.items():
        for field, values in (("training", p.data), ("validation", p.data | p.opened)):
            if name in r.get(field, {}):
                region = Region(m)
                region.constrain(samples[name], values)
                exclude(proof, region, r[field][name])
    return (
        "-- Cross products, compiled conflicts and sign-complete fractional exclusions.\n"
        "-- Model compilation, interval extension, locus search and planning are external.\n"
        "import PhysicsCAS.Response\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
