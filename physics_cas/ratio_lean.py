"""End-to-end lower certificates, finite witnesses and exact infima."""

from fractions import Fraction as Q

from . import ratio
from .ceiling_lean import polynomial
from .ratio_cones import split
from .ratio_problem import parse
from .synthesis_lean import _real

LEMMAS = tuple(
    group + "." + s
    for group, names in (
        (
            "PlaneContraction",
            "square derivs volEq blockEq periods compareBlock sumBound commute energy shiftEnergy majorant zero derivative tangent complete discriminant matrix identity restriction sum_eq small coupled variation compare stress secondBound strict paired sliceState",
        ),
        ("PlaneLimit", "condition result restricted fromSlice fromSign"),
        ("Ratio", "lower both reduced fromSlice fromSign monotone pathOutside"),
    )
    for s in names.split()
)


def combine(fs, w):
    f, g = fs
    q = {m: (1 - w) * f.get(m, 0) + w * g.get(m, 0) for m in f.keys() | g.keys()}
    return {m: v for m, v in q.items() if v}


def packed(items):
    if len(items) == 1:
        return items[0]
    return "⟨" + ", ".join(items) + "⟩"


class Writer:
    def __init__(self, r):
        self.r = r
        self.p = p = parse(r["input"])
        self.model = r["input"]["mode"] == "model"
        self.nvar = p.size
        self.x = [f"x{i}" for i in range(p.size)]
        self.args = " ".join(self.x)
        self.ys = " ".join(self.x[:-1])
        self.params = f"({self.args} : ℝ)"
        self.nn = " ".join(f"(h{i} : 0 ≤ {v})" for i, v in enumerate(self.x))
        self.price = " + ".join(
            f"{_real(k)}*{v}" for k, v in zip(p.prices, self.x[:-1], strict=True)
        )
        self.a = _real(p.floor)
        self.lines = []
        self.facts = []
        self.names = []
        if self.model:
            self.fun = ("PlaneLimit.cubic", "Ratio.secondCost")
            self.unfold = "Ratio.secondCost PlaneLimit.cubic"
            self.holds = "Ratio.Holds"
        else:
            self.fun = ("rawF", "rawG")
            self.holds = "Holds"
            self.unfold = "rawF rawG"
            for key, poly in zip(self.fun, p.forms, strict=True):
                self.lines.append(f"def {key} {self.params} :=\n    {polynomial(poly)}\n")
            guards = " → ".join("0 ≤ " + v for v in self.x[:-1])
            self.lines.append(
                f"def Holds (n : ℝ) : Prop := ∀ {self.ys} e : ℝ,\n"
                f"  {guards} → 0 < e → rawF {self.ys} e < 0 → rawG {self.ys} e < 0 →\n"
                f"  n*e < {self.a}*e + ({self.price})\n"
            )

    def node(self, name, tree, fs):
        y = self.args
        for key, poly in zip(("f", "g"), fs, strict=True):
            self.lines.append(f"def {key}{name} {self.params} :=\n    {polynomial(poly)}\n")
        proof = [
            f"theorem check{name} {self.params} {self.nn} :",
            f"    0 ≤ f{name} {y} ∨ 0 ≤ g{name} {y} := by",
        ]
        if "weight" in tree:
            w = Q(tree["weight"])
            h = combine(fs, w)
            if w in (0, 1):
                key = "g" if w else "f"
                proof.extend(
                    [
                        "  right" if w else "  left",
                        f"  unfold {key}{name}",
                        "  positivity" if h else "  exact le_rfl",
                    ]
                )
            else:
                expr = f"{_real(1 - w)}*f{name} {y}+{_real(w)}*g{name} {y}"
                proof.extend(
                    [
                        f"  have pos : 0 ≤ {expr} := by",
                        f"    rw [show {expr} = {polynomial(h)} by",
                        f"      unfold f{name} g{name}",
                        "      ring]",
                        "    positivity" if h else "    exact le_rfl",
                        "  by_contra! bad",
                        "  linarith",
                    ]
                )
        else:
            i, j, a, b = tree["ray"]
            proof.append(f"  rcases le_total ({a}*x{j}) ({b}*x{i}) with cut | cut")
            for suffix, key, k, l, u, v in (("L", "left", i, j, a, b), ("R", "right", j, i, b, a)):
                child = name + suffix
                self.node(child, tree[key], split(fs, k, l, u, v))
                xs = self.x.copy()
                xs[k] = f"(x{k}-{u}*(x{l}/{v}))"
                xs[l] = f"(x{l}/{v})"
                args = " ".join(xs)
                for symbol, pad in (("f", "  · "), ("g", "    ")):
                    proof.extend(
                        [
                            f"{pad}have {symbol}eq : {symbol}{name} {y} = {symbol}{child} {args} := by",
                            f"      unfold {symbol}{name} {symbol}{child}",
                            "      ring",
                        ]
                    )
                proof.extend(["    rw [feq, geq]", f"    apply check{child} <;> linarith"])
        self.lines.append("\n".join(proof) + "\n")

    def fact(self, name, claim, body):
        self.facts.append("(" + claim + ")")
        self.names.append(name)
        self.lines.append(f"theorem {name} : {claim} := by\n  {body}\n")

    def lower(self, out):
        n = _real(out["factor"])
        self.node("Root", out["tree"], self.p.pull(Q(out["factor"])))
        hs = " ".join(f"h{i}" for i in range(self.nvar - 1))
        proof = [
            f"intro {self.ys} e {hs} he hf hg",
            "by_contra! bad",
            f"let r := {n}*e-({self.a}*e+({self.price}))",
            "have hr : 0 ≤ r := by unfold r; linarith",
            f"have ok := checkRoot {self.ys} r {hs} hr",
        ]
        for k, fun in zip(("f", "g"), self.fun, strict=True):
            proof.extend(
                [
                    f"have {k}eq : {k}Root {self.ys} r = {fun} {self.ys} e := by",
                    f"  unfold {k}Root r {fun}",
                    *(["  unfold PlaneLimit.cubic"] if fun == "Ratio.secondCost" else []),
                    "  ring",
                ]
            )
        proof += ["rw [feq,geq] at ok", "exact ok.elim (not_le.mpr hf) (not_le.mpr hg)"]
        self.fact("lower", f"{self.holds} {n}", "\n  ".join(proof))
        if self.model:
            self.fact(
                "physical",
                f"∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →\n"
                "    0 ≤ c → 0 < Ceiling.energy v a c →\n"
                f"    (LeadingFields.Minimum (OddLattice.grid a) c v → {n}*Ceiling.energy v a c < Ceiling.casimir v a c) ∧\n"
                f"    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → {n}*Ceiling.energy v a c < Ceiling.casimir v a c)",
                "intro v a c hp hc he\n  exact ⟨fun h => Ratio.fromSign lower hp hc h he,\n"
                "    fun b h => Ratio.fromSlice lower hp hc b h he⟩",
            )

    def sharp(self, out):
        path = out["path"]
        n = _real(out["factor"])
        ys = [f"({v}*(1+t))" for v in path["vertex"]]
        ev = _real(path["energy"])
        args = " ".join([*ys, ev])
        proof = [
            "intro m gt hm",
            f"let t := (m-{n})/({n}-{self.a})",
            "have ht : 0<t := div_pos (sub_pos.mpr gt) (by norm_num)",
        ]
        for key, fun, curve in zip(("f", "g"), self.fun, path["curves"], strict=True):
            inside = " + ".join(f"{_real(-Q(c))}*t^{i}" for i, c in enumerate(curve) if Q(c))
            proof.extend(
                [
                    f"have h{key} : {fun} {args} < 0 := by",
                    f"  rw [show {fun} {args} = -({inside}) by",
                    f"    unfold {fun}",
                    *(["    unfold PlaneLimit.cubic"] if fun == "Ratio.secondCost" else []),
                    "    ring]",
                    "  exact neg_neg_of_pos (by positivity)",
                ]
            )
        inst = " ".join(["(by positivity)"] * self.nvar)
        proof.extend([f"have bad := hm {args} {inst} hf hg", "unfold t at bad", "linarith"])
        self.fact("sharp", f"∀ m : ℝ, {n}<m → ¬ {self.holds} m", "\n  ".join(proof))

    def upper(self, out):
        args = " ".join(map(_real, out["at"]))
        inst = " ".join(["(by norm_num)"] * self.nvar)
        proof = ["intro hm"]
        for key, fun in zip(("f", "g"), self.fun, strict=True):
            extra = ",PlaneLimit.cubic" if fun == "Ratio.secondCost" else ""
            proof.append(f"have h{key} : {fun} {args} < 0 := by norm_num [{fun}{extra}]")
        proof.extend([f"have bad := hm {args} {inst} hf hg", "norm_num at bad"])
        self.fact("upper", f"¬ {self.holds} {_real(out['ratio'])}", "\n  ".join(proof))

    def finish(self):
        lo, hi = self.r["lower"], self.r["upper"]
        if lo:
            self.lower(lo)
            if "path" in lo:
                self.sharp(lo)
        if hi:
            self.upper(hi)
        if not self.names:
            args = " ".join(["1"] * self.nvar)
            for i, (fun, f) in enumerate(zip(self.fun, self.p.forms, strict=True)):
                extra = ",PlaneLimit.cubic" if fun == "Ratio.secondCost" else ""
                self.fact(
                    f"sample{i}",
                    f"{fun} {args} = {_real(sum(f.values()))}",
                    f"norm_num [{fun}{extra}]",
                )
        self.lines.append(
            "theorem constraints :\n    "
            + " ∧\n    ".join(self.facts)
            + " :=\n  "
            + packed(self.names)
            + "\n"
        )
        return "\n".join(self.lines)


def certificate(report):
    r = ratio.audit(report)
    comment = (
        "Only the two evaluations at the unit vector."
        if not r["lower"] and not r["upper"]
        else "Upper witnesses and sharpness apply only to the strict polynomial tests."
    )
    return (
        "-- "
        + comment
        + "\nimport PhysicsCAS.Ratio\n\nnoncomputable section\nnamespace Generated\n"
        "set_option maxHeartbeats 13000000\nset_option maxRecDepth 24000\n"
        "set_option linter.unusedVariables false\n\n"
        + Writer(r).finish()
        + "\nend Generated\n\n#print axioms Generated.constraints\n"
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
