"""Prove a global cost lower bound, matching families and trial arithmetic."""

from fractions import Fraction as Q

from . import flux_lean as fl
from . import rescale
from . import rescale_robust as robust
from .campaign_lean import Certificates
from .casimir_lean import facts
from .flux_lean import q
from .repair_fit import unpack
from .synthesis_lean import _linear, _real

LEMMAS = tuple(
    f"{group}.{name}"
    for group, names in (
        (
            "FluxBalance",
            "agree recover valid fixed balanced budget costs second wall mixed split defect bound strict zero radialCost pressure signs",
        ),
        (
            "FluxPath",
            "envelope physical partialSlope response inverse growth falling noReturn rising retune",
        ),
        ("FluxSharp", "sufficient exampleState unique"),
        ("FluxTrial", "commute volume gauge scale exactTrial factor"),
        ("Rescale", "coefficient positive finite drop negative robust boundary"),
        ("MonotoneBranch", "compare scaleSlope scaled"),
        ("Minimum", "growth interval isolate transverse"),
        ("GramFloor", "sum_eq gram small floor integer"),
        ("FluxClass", "realizes inverse full"),
    )
    for name in names.split()
)


def bind(xs, ty):
    return (" (" + " ".join(xs) + " : " + ty + ")") if xs else ""


def proj(i, n):
    return "bad" + ".2" * i + (".1" if i + 1 < n else "")


def lower(p, rows, variables, paid, res, name="admissible"):
    costs = [f"b{i}" for i in paid]
    statements = []
    for i, r in enumerate(rows):
        eq = f"{_linear(r.row)} = {_real(r.residual)}"
        statements.append(f"({eq} ∨ {r.price} ≤ b{i})" if r.price else eq)
    p.blocks.append(
        f"def {name}{bind(variables, 'ℝ')}{bind(costs, 'ℕ')} : Prop :=\n  "
        + " ∧\n  ".join(statements)
    )
    names = " ".join(variables + costs)
    total = " + ".join(costs) or "(0:ℕ)"
    conclusion = "False" if res["cost"] is None else f"{res['cost']} ≤ {total}"
    goal = f"∀{bind(variables, 'ℝ')}{bind(costs, 'ℕ')}, {name} {names} → {conclusion}"
    hs = [f"h{i}" for i in range(len(rows))]
    proof = [f"intro {names} h", f"unfold {name} at h"]
    if len(rows) > 1:
        proof.append("rcases h with ⟨" + ", ".join(hs) + "⟩")
    else:
        proof = [f"intro {names} h0", f"unfold {name} at h0"]
    for j, w in enumerate(res["conflicts"]):
        combo = dict(sorted(unpack(w, len(rows)).items()))
        idx = [i for i in combo if rows[i].price]
        if idx:
            cut = " ∨ ".join(f"{rows[i].price} ≤ b{i}" for i in idx)
            proof.extend([f"have cut{j} : {cut} := by", "  by_contra! bad"])
            for k, i in enumerate(idx):
                proof.append(f"  have s{i} := h{i}.resolve_right (not_le.mpr {proj(k, len(idx))})")
        pad = "  " if idx else ""
        terms = [f"{_real(c)} * {'s' if i in idx else 'h'}{i}" for i, c in combo.items()]
        proof.extend(
            [
                pad + "have contra : (0:ℝ) = 1 := by",
                pad + "  linear_combination " + " + ".join(terms),
                pad + "exact zero_ne_one contra",
            ]
        )
    if res["cost"] is not None:
        proof.extend(["clear " + " ".join(hs), "omega"])
    p.claim(goal, "\n  ".join(proof))


def expression(row, point, basis):
    values = []
    for j, a in enumerate(row):
        if a:
            at = [_real(point[j])] + [f"{_real(b[j])}*t{k}" for k, b in enumerate(basis) if b[j]]
            values.append(f"{_real(a)}*(" + " + ".join(at) + ")")
    return " + ".join(values) or "(0:ℝ)"


def upper(p, rows, variables, paid, res, readings, predicate="admissible"):
    for fam in res["families"]:
        point, basis = fam["point"], fam["basis"]
        witness = [_real(x) for x in point] + [
            str(rows[i].price if i in fam["omitted"] else 0) for i in paid
        ]
        costs = [f"b{i}" for i in paid]
        names = " ".join(variables + costs)
        total = " + ".join(costs) or "(0:ℕ)"
        goal = f"∃{bind(variables, 'ℝ')}{bind(costs, 'ℕ')}, {predicate} {names} ∧ {total} = {res['cost']}"
        p.claim(goal, "refine ⟨" + ", ".join(witness) + f", ?_⟩\n  norm_num [{predicate}]")
        eq = []
        for r in rows:
            off = Q(fam["offsets"].get(r.name, "0"))
            eq.append(f"{expression(r.row, point, basis)} = {_real(r.residual + off)}")
        for name, row in readings.items():
            d = fam["readings"][name]
            values = [_real(d["at"])] + [f"{_real(x)}*t{k}" for k, x in enumerate(d["slopes"])]
            eq.append(expression(row, point, basis) + " = " + " + ".join(values))
        ts = [f"t{i}" for i in range(len(basis))]
        p.claim(
            (f"∀{bind(ts, 'ℝ')},\n  " if ts else "") + " ∧\n  ".join(eq),
            ("intro " + " ".join(ts) + "\n  " if ts else "")
            + ("refine ⟨" + ", ".join(["?_"] * len(eq)) + "⟩ <;> ring" if len(eq) > 1 else "ring"),
        )


def trial(p, r):
    row, end = r["row"], r["destination"]
    fl.minimum(p, 0, row)
    for item in (row, end):
        fl.integers(p, item, item["fiber"])
    x, y, g = row["flux"]
    a, b, c = end["flux"]
    k = r["input"]["factor"]
    checks = [
        f"({x}:ℤ) = ({a})*{k}",
        f"({b}:ℤ) = {y}*{k}",
        f"({g}:ℤ) = {c}*{k}",
        f"({k}:ℕ)^6 = {r['gauge_squared_factor']}",
        f"1 / ({k}:ℚ)^20 = {q(r['planck_squared_factor_cubed'])}",
        f"0 < {q(r['A'][0])} - {q(r['J'][1])}",
    ]
    for i in range(2):
        A, J = q(r["A"][i]), q(r["J"][1 - i])
        checks.extend(
            [
                f"{q(r['defect'][i])} = 2*{A}-{J}",
                f"{q(r['drop'][i])} = (1-1/{k})*((1+1/{k})*{A}-{J})",
                f"{q(r['normalized'][i])} = {q(row['energy'][i])}-{q(r['drop'][1 - i])}",
                f"{q(r['energy'][i])} = {k}^14*{q(r['normalized'][i])}",
            ]
        )
    if r["status"] == "negative":
        checks.append(f"{q(r['energy'][1])} < 0")
    if r["status"] == "positive":
        checks.append(f"0 < {q(r['energy'][0])}")
    facts(p, checks)


def certificate(report):
    r = rescale.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 48000000\nset_option maxRecDepth 24000")
    if r["input"]["mode"] == "trial":
        trial(p, r)
    else:
        _, names, rows, readings = rescale.parse(r["input"])
        variables = [f"z{i}" for i in range(len(names))]
        paid = [i for i, row in enumerate(rows) if row.price]
        lower(p, rows, variables, paid, r["result"])
        upper(p, rows, variables, paid, r["result"], readings)
        margin = r["stability"]
        if "check" in margin:
            alt = margin["check"]
            priced = robust.changed(rows, r["result"], margin)
            lower(p, priced, variables, paid, alt, "stressed")
            upper(p, priced, variables, paid, alt, readings, "stressed")
            if margin["status"] == "boundary":
                rho = Q(margin["radius"])
                (mask,) = robust.selected(r["result"])
                for other in sorted(robust.selected(alt) - {mask}, key=lambda x: sorted(x)):
                    u = sum(rows[i].price for i in mask - other)
                    v = sum(rows[i].price for i in other - mask)
                    facts(
                        p,
                        [
                            f"0 < {q(u)} ∧ {q(u)} < {q(v)}",
                            f"({q(v)}-{q(u)})/({q(v)}+{q(u)}) = {q(rho)}",
                        ],
                    )
    return (
        "-- Optimal cost over the reals or rational finite-trial arithmetic.\n"
        "-- Model assembly, full enumeration and interval evaluation are external.\n"
        "import PhysicsCAS.Rescale\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
