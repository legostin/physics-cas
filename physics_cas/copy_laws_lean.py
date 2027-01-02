"""Turn a discovered basis and verified coordinate maps into an iff, without samples."""

from fractions import Fraction as Q


def polynomial(row):
    return " + ".join(f"({k}:ℂ)*" + "*".join(word) for k, word in row)


def combine(matrix, index, prefix):
    terms = []
    for idx, num in zip(matrix["rows"], matrix["coefficients"][index], strict=True):
        if Q(num):
            terms.append(f"({num}:ℂ)*{prefix}{idx}")
    return " + ".join(terms)


def discover(r):
    laws = r["search"][-1]["new"]
    pairs = r["wedges"]
    forward = r["laws_from_wedges"]
    inverse = r["wedges_from_laws"]
    variable = " ".join(r["coordinates"])
    spec = " ∧\n    ".join("(" + polynomial(row) + ")=0" for row in laws)
    lines = [
        "open CopyBound.Cubic",
        f"theorem constraints ({variable} : ℂ) :",
        f"    Fits (datum {variable}) ↔",
        f"    {spec} := by",
        f"  have s : shaped (datum {variable}) := ⟨{','.join(r['coordinates'])},rfl⟩",
        "  rw [Cubic.criterion s]",
        "  constructor",
        "  · intro h",
    ]
    for k in forward["rows"]:
        i, j = pairs[k]
        lines.append(f"    have w{k} := h {i} {j} (by decide)")
    lines += [
        "    norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,",
        "      Fin.sum_univ_succ,datum] at " + " ".join(f"w{k}" for k in forward["rows"]),
        "    refine ⟨" + ",".join("?_" for _ in laws) + "⟩",
    ]
    for k in range(len(laws)):
        lines.append("    · linear_combination " + combine(forward, k, "w"))
    lines += ["  · rintro ⟨" + ",".join(f"h{k}" for k in range(len(laws))) + "⟩ i j ij"]
    for k, (i, j) in enumerate(pairs):
        lines += [
            f"    have w{k} : wedge (datum {variable}) {i} {j}=0 := by",
            "      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,",
            "        Fin.sum_univ_succ,datum]",
            "      linear_combination " + combine(inverse, k, "h"),
        ]
    lines.append("    fin_cases i <;> fin_cases j")
    for i in range(5):
        for j in range(5):
            if i < j:
                lines.append(f"    · exact w{pairs.index([i, j])}")
            else:
                lines.append(f"    · exact ((by decide : ¬ ({i}:Fin 5)<{j}) ij).elim")
    return ["\n".join(lines)]
