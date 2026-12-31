"""Produce an unconditional proof of the compiled form or a finite witness."""

from fractions import Fraction as Q

from . import ceiling
from . import ceiling_cones as cones
from .synthesis_lean import _real

LEMMAS = tuple(
    f"{group}.{name}"
    for group, names in (
        ("ScaleCurvature", "derivative profileEq mixed identities direction restriction"),
        (
            "WindingTrial",
            "sandwich compare comparison majorant slopeUpper pressure both bound commute volume moved toState regular",
        ),
        ("CeilingBudget", "restrictGap limit cubic"),
        ("EnergyLimit", "reduce reduced sufficient boundAt"),
        ("LeadingFields", "vol value pull shearTest scales orbital well winding limit sliceLimit"),
        ("OddLattice", "least nz one five coordinate fibre linear converges"),
        ("Ceiling", "fromSign frontier fromSlice ten descend obstruction"),
    )
    for name in names.split()
)


def polynomial(poly):
    def term(m, v):
        return " * ".join(
            [_real(v)] + [f"x{i}" + (f"^{k}" if k > 1 else "") for i, k in enumerate(m) if k]
        )

    return " +\n    ".join(term(m, c) for m, c in sorted(poly.items(), reverse=True)) or "(0 : ℝ)"


class Prover:
    def __init__(self, r):
        self.axes, self.poly, self.d, self.strict, _ = ceiling.parse(r["input"])
        self.n = len(self.axes)
        self.var = [f"x{i}" for i in range(self.n)]
        self.args = " ".join(self.var)
        self.params = f"({self.args} : ℝ)"
        self.condition = " ".join(f"(h{i} : 0 ≤ {v})" for i, v in enumerate(self.var))
        if self.strict:
            self.condition += " (hn : 0 < " + "+".join(self.var) + ")"
        self.relation = "<" if self.strict else "≤"
        self.lines = []
        self.factor = (
            _real(ceiling.rat(r["input"]["factor"])) if r["input"]["mode"] == "model" else None
        )

    def leaf(self, p):
        if not self.strict:
            return ["  positivity" if p else "  exact le_rfl"]
        pure = {
            cones.unit(self.n, i, self.d): p[cones.unit(self.n, i, self.d)] for i in range(self.n)
        }
        other = {m: c for m, c in p.items() if m not in pure}
        pos = " ∨ ".join("0 < " + x for x in self.var)
        split = " | ".join("h" for x in self.var)
        common = [
            f"  have nz : {pos} := by",
            "    by_contra! h",
            "    linarith",
            f"  have hp : 0 < {polynomial(pure)} := by",
            f"    rcases nz with {split} <;> positivity" if self.n > 1 else "    positivity",
        ]
        if not other:
            return common + ["  exact hp"]
        return common + [
            f"  have hq : 0 ≤ {polynomial(other)} := by positivity",
            "  convert add_pos_of_pos_of_nonneg hp hq using 1",
            "  ring",
        ]

    def node(self, name, tree, p):
        args = self.args
        self.lines.append(f"def f{name} {self.params} :=\n    {polynomial(p)}\n")
        proof = [
            f"theorem proof{name} {self.params} {self.condition} :",
            f"    0 {self.relation} f{name} {args} := by",
        ]
        if "leaf" in tree:
            proof.append(f"  unfold f{name}")
            proof.extend(self.leaf(p))
        else:
            i, j, a, b = tree["ray"]
            proof.append(f"  rcases le_total ({a}*x{j}) ({b}*x{i}) with cut | cut")
            for suffix, child, k, l, u, v in (
                ("L", "left", i, j, a, b),
                ("R", "right", j, i, b, a),
            ):
                self.node(name + suffix, tree[child], cones.substitute(p, k, l, u, v))
                variables = self.var.copy()
                variables[k] = f"(x{k} - {u}*(x{l}/{v}))"
                variables[l] = f"(x{l}/{v})"
                region = " ".join(variables)
                proof.extend(
                    [
                        f"  · have e : f{name} {args} = f{name + suffix} {region} := by",
                        f"      unfold f{name} f{name + suffix}",
                        "      ring",
                        "    rw [e]",
                        f"    apply proof{name + suffix} <;> linarith",
                    ]
                )
        self.lines.append("\n".join(proof) + "\n")

    def start(self, r):
        if r["status"] == "proved":
            self.node("Root", r["tree"], self.poly)
            if self.factor:
                self.lines.append(
                    f"theorem constraints : EnergyLimit.Positive {self.factor} := by\n"
                    f"  intro {self.args} h0 h1 h2 h3 hn\n"
                    f"  have e : EnergyLimit.form {self.factor} {self.args} = fRoot {self.args} := by\n"
                    "    unfold EnergyLimit.form fRoot\n    ring\n"
                    f"  rw [e]\n  exact proofRoot {self.args} h0 h1 h2 h3 hn\n"
                )
            else:
                self.lines.append(
                    f"theorem constraints {self.params} {self.condition} :\n"
                    f"    0 {self.relation} fRoot {self.args} := proofRoot {self.args} "
                    + " ".join(f"h{i}" for i in range(self.n))
                    + (" hn" if self.strict else "")
                    + "\n"
                )
            return
        self.lines.append(f"def fRoot {self.params} :=\n    {polynomial(self.poly)}\n")
        pt = r.get("point", [1] * self.n)
        v = _real(Q(cones.value(self.poly, pt)))
        args = " ".join(map(str, pt))
        eq = f"fRoot {args} = {v}"
        if self.factor:
            eq += f" ∧ EnergyLimit.form {self.factor} {args} = {v}"
        if r["status"] == "counterexample":
            eq += " ∧ " + v + (" ≤ 0" if self.strict else " < 0")
            eq += " ∧ " + " ∧ ".join(f"0 ≤ {_real(k)}" for k in pt)
            eq += " ∧ 0 < " + "+".join(_real(k) for k in pt)
        self.lines.append(
            f"theorem constraints : {eq} := by\n  norm_num [fRoot"
            + (",EnergyLimit.form" if self.factor else "")
            + "]\n"
        )


def source(report, library=False):
    r = ceiling.audit(report)
    p = Prover(r)
    p.start(r)
    settings = "set_option maxHeartbeats 9000000\nset_option maxRecDepth 12000\nset_option linter.unusedVariables false\n"
    body = settings + "\n" + "\n".join(p.lines)
    if library:
        return (
            "module\n\npublic import PhysicsCAS.CeilingCore\n\n"
            "/-! Generated from examples/ceiling/demo.toml. Rebuilt by scripts/ceiling. -/\n"
            "@[expose] public section\nnoncomputable section\nnamespace CeilingCone\n"
            + body
            + "\nend CeilingCone\n"
        )
    comment = {
        "unresolved": "A single evaluation only. No sign result.",
        "proved": "Full orthant, including boundary faces. Strict signs exclude the origin.",
        "counterexample": "Exact failing value of the form. A model witness need not be a physical state.",
    }
    if p.factor and r["status"] == "proved":
        body = body.replace("theorem constraints :", "theorem sign :")
        body += (
            f"\ntheorem constraints {{v : ScaleOrbit.Point}} {{a c : ℝ}} (h : LeadingFields.Periods v)\n"
            "    (hc : 0 ≤ c) (he : 0 < Ceiling.energy v a c) :\n"
            "    (LeadingFields.Minimum (OddLattice.grid a) c v →\n"
            f"        {p.factor}*Ceiling.energy v a c < Ceiling.casimir v a c) ∧\n"
            "    (v.b = 0 → LeadingFields.Slice (OddLattice.grid a) c v →\n"
            f"        {p.factor}*Ceiling.energy v a c < Ceiling.casimir v a c) :=\n"
            "  ⟨fun hm => Ceiling.fromSign (by norm_num) sign h hc hm he,\n"
            "    fun hb hm => Ceiling.fromSlice (by norm_num) sign h hc hb hm he⟩\n"
        )
    return (
        "-- " + comment[r["status"]] + "\nimport PhysicsCAS.Ceiling\n\nnoncomputable section\n"
        "namespace Generated\n"
        + body
        + "\nend Generated\n\n#print axioms Generated.constraints\n"
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )


def certificate(report):
    return source(report)
