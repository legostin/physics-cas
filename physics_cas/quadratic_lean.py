"""Lean certificates for positive mixtures and separating sums of squares."""

from .bands import dot
from .synthesis_lean import Proof, _linear, _real


def _form(matrix, values):
    terms = [
        f"{_real(c)} * {values[i]} * {values[j]}"
        for i in range(matrix.rows)
        for j in range(i, matrix.cols)
        if (c := matrix[i, j] * (1 if i == j else 2))
    ]
    return "(" + (" + ".join(terms) or "(0 : ℝ)") + ")"


class QuadraticProof(Proof):
    def record(self, forms, bounds, result, window):
        if result.modes or result.status == "COMPATIBLE":
            modes = result.modes
            conditions = [f"0 < {_real(m.strength)}" for m in modes]
            size = " + ".join(_real(m.strength) for m in modes) or "(0 : ℝ)"
            ray = result.status == "UNBOUNDED"
            if window is not None:
                conditions.extend([f"{_real(window[0])} ≤ {size}", f"{size} ≤ {_real(window[1])}"])
            else:
                conditions.append(f"{size} = {_real(1 if ray else result.lower)}")
            for j, b in enumerate(bounds):
                terms = []
                for m in modes:
                    axis = list(map(_real, m.axis))
                    q = _form(forms[m.sector][j], axis)
                    coeff = m.strength / dot(m.axis, m.axis)
                    terms.append(f"{_real(coeff)} * {q}")
                conditions.append(f"{' + '.join(terms) or '0'} ≤ {_real(0 if ray else b)}")
            self.claim(" ∧\n  ".join(conditions), "norm_num")
        if not result.prices:
            return
        p = result.prices
        alpha = _real(result.floor)
        conditions = [f"0 < {_real(v)}" for v in p if v]
        rhs = " + ".join(f"{_real(v)} * {_real(b)}" for v, b in zip(p, bounds, strict=True) if v)
        if window is not None:
            conditions.extend(f"{rhs} < {alpha} * {_real(t)}" for t in window)
        else:
            conditions.extend([f"0 < {alpha}", f"{rhs} = {alpha} * {_real(result.upper)}"])
        self.claim(" ∧\n  ".join(conditions), "norm_num")
        for sector, terms in result.certificates.items():
            matrices = forms[sector]
            n = matrices[0].rows
            z = [f"z{i}" for i in range(n)]
            args = " ".join(z)
            lhs = alpha + " * (" + " + ".join(f"{x}^2" for x in z) + ")"
            poly = " + ".join(
                f"{_real(w)} * {_form(a, z)}" for w, a in zip(p, matrices, strict=True) if w
            )
            squares = " + ".join(f"{_real(a)} * ({_linear(v)})^2" for a, v in terms)
            goal = f"∀ {args} : ℝ, {lhs} ≤ {poly}"
            if terms:
                steps = (
                    f"intro {args}\n  rw [show {poly} = {lhs} + ({squares}) by ring]\n"
                    "  exact le_add_of_nonneg_right (by positivity)"
                )
            else:
                steps = f"intro {args}\n  exact le_of_eq (by ring)"
            self.claim(goal, steps)
