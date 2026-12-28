"""Kernel arithmetic on Taylor moments and the one-scale mass tests."""

from fractions import Fraction as Q

from . import vacuum
from .campaign_lean import Certificates
from .synthesis_lean import _real

LEMMAS = tuple(
    "VacuumLaw." + name
    for name in (
        "exponential",
        "argumentRate",
        "second",
        "collect",
        "collapse",
        "det",
        "upper",
        "right",
        "sign",
        "saddle",
        "hierarchy",
        "massRatio",
        "screen",
        "reflection",
        "scaled",
        "derivative",
        "reflected",
        "angles",
        "octagon",
        "tail",
        "nonnegative",
        "twist",
    )
)


def box(bounds):
    a, b = bounds
    return f"⟨{a}, {b}⟩"


def cell(proof, group, line, positive, demand):
    first, end, t = group["start"], group["last"] + 1, group["t_upper"]
    steps = ", ".join("⟨" + ", ".join(map(str, row)) + "⟩" for row in group["walks"])
    terms = f"⟨{first}, {end}, {t}, {box(line['x'])}, {str(positive).lower()}, [{steps}]⟩"
    vals = " ".join(box(a) for a in [*line["scaled"], line["det_scaled"], line["diagonal_gap"]])
    i, j, k = group["powers"]
    goal = f"Model.body {terms}\n    {i} {j} {k} {vals} = true"
    if goal not in proof.checked:
        proof.checked.add(goal)
        proof.claim(goal, "decide +kernel")
    low, high = line["det_scaled"]
    test = line["test"]
    checks = []
    if test == "saddle":
        checks.append(f"({high}:ℚ)<0")
    if "sign" in line:
        checks.append(f"0<({low}:ℚ)")
        a, c = line["scaled"][0]
        checks.append(f"0<({a}:ℚ)" if line["sign"] == -1 else f"({c}:ℚ)<0")
        u, v, w = map(box, line["scaled"])
        d = line["det_order"]
        A = f"((I.mk 0 ({t})).pow {i} |>.mul {u})"
        C = f"((I.mk 0 ({t})).pow {k} |>.mul {w})"
        checks.append(
            f"({line['frequency_ratio_sq_min']}:ℚ) ≤ max 1 "
            f"((max {A}.abs.lo {C}.abs.lo)^2/(({high})*({t})^{d}))"
        )
        if "diagonal_times_ratio_sq_max" in line:
            gap = line["diagonal_gap"][0]
            checks.extend(
                [
                    f"0 < ({gap}:ℚ)",
                    f"({d}:ℕ) ≤ {j}",
                    (
                        f"2*(I.abs {v}).hi*({t})^{j - d}*({A}.add {C}).abs.hi^2 ≤ "
                        f"({line['diagonal_times_ratio_sq_max']}:ℚ)*({gap})*({low})"
                    ),
                    (
                        f"min 1 (2*(I.abs {v}).hi*({t})^{j}/({gap})) ≤ "
                        f"({line['diagonal_response_max']}:ℚ)"
                    ),
                ]
            )
    if test in ("clock", "passes"):
        z = line["det_order"]
        multiplier = f"(4*(({demand}:ℚ)^2-1))"
        gap, cap = line["diagonal_gap"]
        if test == "clock":
            # A strict clock rejection at arbitrarily small t requires d=0.
            checks.append(f"({gap}:ℚ) ≤ {cap}")
            checks.append(f"({cap}:ℚ)^2 < {multiplier}*({low})*(0:ℚ)^{z}")
        else:
            checks.append(f"{multiplier}*({high})*({t})^{z} ≤ ({gap}:ℚ)^2")
    goal = " ∧\n  ".join(checks)
    if goal and goal not in proof.checked:
        proof.checked.add(goal)
        proof.claim(goal, "decide +kernel")


def certificate(report):
    z = vacuum.audit(report)
    proof = Certificates()
    proof.blocks.append("open VacuumLaw.Check\nset_option maxRecDepth 12000")
    lo, hi = map(Q, z["coupling"])
    proof.number(f"1 < {_real(min(abs(lo), abs(hi)))}")
    for row in z["groups"]:
        if row["all_scales"] == "saddle":
            proof.number(f"2 ≤ {_real(min(abs(lo), abs(hi)))}^2")
        for line in row["cells"]:
            cell(proof, row, line, lo > 0, z["demand"])
    return (
        "-- Exact interval arithmetic on supplied Taylor moments. Group selection,\n"
        "-- compilation of the moments, and physical assumptions are external.\n"
        "import PhysicsCAS.Vacuum\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {s}\n" for s in LEMMAS)
    )
