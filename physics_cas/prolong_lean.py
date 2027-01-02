"""Emit implications from the original derivative constraints over a field.

The generated theorem derives the higher jets from first derivatives.
Only indexed identifiers and validated rational polynomials enter Lean.
"""

from fractions import Fraction as Q
from itertools import combinations

from . import prolong
from .copy_algebra import check
from .prolong_model import sparse

LEMMAS = ()


def apply(key, s):
    for j in reversed(key):
        s = f"(D{j} {s})"
    return s


def write_term(c, powers, variables, expand=False):
    factors = [f"({c} : K)"] if c != 1 else []
    for i, n in powers:
        value = variables[i]
        if expand:
            factors.extend([value] * n)
        else:
            factors.append(value if n == 1 else f"{value}^{n}")
    return " * ".join(factors) or "(1 : K)"


def formula(x, syms, names, expand=False):
    terms = []
    for m, c in sorted(sparse(x, syms).items(), reverse=True):
        terms.append(write_term(c, [(i, n) for i, n in enumerate(m) if n], names, expand))
    return "(" + (" + ".join(terms) or "(0 : K)") + ")"


def forbidden(key, allowed):
    j = next(x for x in key if x not in allowed)
    rest = list(key)
    rest.remove(j)
    return rest, j


def certificate(row):
    prolong.audit(row)
    check(row["laws"], "Нет найденных следствий для проверки в Lean")
    m = prolong.base_model(row["input"])
    fields = m.jets.fields
    axes = range(len(m.jets.axes))
    ys = [f"x{i}" for i in range(len(fields))]
    z = [apply(k, ys[i]) for i, k in (m.coords[x] for x in m.variables)]
    attrs = [f"({' '.join(f'D{i}' for i in axes)} : Op K)", f"({' '.join(ys)} : K)"]
    proof, commute, zeros = [], [], []
    for a, b in combinations(axes, 2):
        c = f"c{b}_{a}"
        attrs.append(f"({c} : ∀ x, D{b} (D{a} x)=D{a} (D{b} x))")
        commute.append(c)
    for i, allowed in enumerate(m.inputs):
        for j in axes:
            if j not in allowed:
                attrs.append(f"(f{i}_{j} : D{j} x{i}=0)")
                zeros.append(f"f{i}_{j}")
    used = sorted({k for law in row["laws"] for k, _, _ in law["multipliers"]})
    relevant = [m.zero[k] for k in used] + m.guards
    for i, k in m.coords.values():
        if len(k) <= 1 or set(k) <= m.inputs[i]:
            continue
        if not any(
            ysym == fields[i] and all(k.count(j) <= key.count(j) for j in k)
            for idx, key, _ in relevant
            for ysym in m.forms[idx].free_symbols
        ):
            continue
        rest, j = forbidden(k, m.inputs[i])
        name = f"z{len(zeros)}"
        deriv = apply(k, ys[i])
        raw = apply([*rest, j], ys[i])
        proof.extend(
            [
                f"have {name} : {deriv}=0 := by",
                f"  have a : {raw}=0 := by rw [f{i}_{j}]; simp only [map_zero]",
                "  simpa only [" + ", ".join(commute) + "] using a"
                if deriv != raw
                else "  exact a",
            ]
        )
        zeros.append(name)
    raw = [formula(f, fields, ys, True) for f in m.forms]
    rewrite = ", ".join(
        [
            "dprod",
            "map_add",
            "map_sub",
            "map_neg",
            "map_zero",
            "dn",
            "Derivation.map_one_eq_zero",
            "Derivation.leibniz_div",
            "smul_eq_mul",
            "zero_mul",
            "mul_zero",
            "zero_add",
            "add_zero",
            "sub_zero",
            "neg_zero",
            *commute,
            *zeros,
        ]
    )

    def compute(i, key, expr, label):
        source = apply(key, raw[i])
        compiled = formula(expr, m.variables, z)
        proof.append(f"have {label} : {source} = {compiled} := by")
        if not key or (m.forms[i].is_Symbol and tuple(sorted(key)) == tuple(key)):
            proof.append("  ring")
        else:
            proof.extend(
                [
                    "  apply sub_eq_zero.mp",
                    f"  simp (config := {{ failIfUnchanged := false }}) only [{rewrite}]",
                    "  ring",
                ]
            )
        return compiled

    fixed = set()
    for k in used:
        i, key, expr = m.zero[k]
        rest, j = forbidden(key, m.outputs[i])
        label = f"h{i}_{j}"
        if label not in fixed:
            attrs.append(f"({label} : D{j} {raw[i]} = 0)")
            fixed.add(label)
        poly = compute(i, [*rest, j], expr, f"eq{k}")
        proof.extend([f"have e{k} : {poly} = 0 := by", f"  rw [←eq{k}, {label}]"])
        if rest:
            proof.append("  simp only [map_zero]")
    guard = "(1 : K)"
    nz = "one_ne_zero"
    for k, (i, key, expr) in enumerate(m.guards):
        attrs.append(f"(g{k} : {apply(key, raw[i])} ≠ 0)")
        poly = compute(i, key, expr, f"ag{k}")
        proof.append(f"have ne{k} : {poly} ≠ 0 := by rw [←ag{k}]; exact g{k}")
        guard = f"({guard} * {poly})"
        nz = f"(mul_ne_zero {nz} ne{k})"
    proof.append(f"have guard : {guard} ≠ 0 := {nz}")
    if row["power"] != 1:
        proof.append(f"have guardPower : {guard}^{row['power']} ≠ 0 := pow_ne_zero _ guard")
    targets = []
    for k, law in enumerate(row["laws"]):
        target = formula(prolong.expression(m, law), fields, ys)
        targets.append(f"{target}=0")
        terms = [f"({write_term(Q(c), powers, z)}) * e{i}" for i, powers, c in law["multipliers"]]
        finish = "linear_combination " + " +\n    ".join(terms) if terms else "ring"
        proof.extend(
            [
                f"have law{k} : {target}=0 := by",
                "  apply mul_left_cancel₀ guard" + ("Power" if row["power"] != 1 else ""),
                "  rw [mul_zero]",
                f"  {finish}",
            ]
        )
    names = [f"law{k}" for k in range(len(targets))]
    proof.append("exact " + ("⟨" + ", ".join(names) + "⟩" if len(names) > 1 else names[0]))
    return (
        "import PhysicsCAS.CrossBase\nimport Mathlib.Tactic.LinearCombination\n"
        "import Mathlib.Tactic.Ring\n\nset_option autoImplicit false\n"
        "set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\n"
        "set_option linter.unusedSimpArgs false\nnamespace Generated\nopen Cross\n\n"
        "theorem constraints {K : Type} [Field K] [CharZero K]\n    "
        + "\n    ".join(attrs)
        + " :\n    "
        + " ∧\n    ".join(targets)
        + " := by\n  "
        + "\n  ".join(proof).replace("\n    +", "\n      +")
        + "\n\nend Generated\n\n#print axioms Generated.constraints\n"
    )
