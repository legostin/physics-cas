"""Lean certificates of denominator sign, an attaining allocation and an envelope."""

from fractions import Fraction as Q

from . import tradeoff
from .ceiling_cones import value
from .ceiling_lean import Prover, polynomial
from .ratio_lean import packed
from .synthesis_lean import _real
from .tradeoff_bound_lean import bound
from .tradeoff_problem import parse, unpack

LEMMAS = tuple(
    group + "." + s
    for group, names in (
        (
            "GaugeCurve",
            "basePos normalize allowance estimate combine state tangentLine at190 productBounds",
        ),
        ("Tradeoff", "simplifyProduct productMass asDeficit assemble fromSlice fromSign"),
    )
    for s in names.split()
)


def cone(n, d, name, f, tree, strict=False):
    # Reuse the general orthant prover, including when f is identically zero.
    opts = {
        "mode": "form",
        "axes": [f"x{i}" for i in range(n)],
        "goal": "positive" if strict else "nonnegative",
        "terms": [[1, max(d, 1)] + [0] * (n - 1)],
    }
    a = Prover({"input": opts})
    a.node(name, tree, f)
    return "\n".join(a.lines)


def names(n):
    return [f"x{i}" for i in range(n)]


def nn_vars(axes):
    return " → ".join(f"0 ≤ {v}" for v in axes) + " → 0 < " + "+".join(axes)


def quotient(pair, args):
    return f"{pair[0]} {args} / {pair[1]} {args}"


def curve_form(row):
    d = len(row) - 1
    return " + ".join(f"{_real(k)}*d^{d - i}*e^{i}" for i, k in enumerate(row) if Q(k)) or "(0 : ℝ)"


class Proof:
    def __init__(self, r):
        self.r = r
        self.p = p = parse(r["input"])
        self.x = x = names(p.n)
        self.args = xs = " ".join(x)
        self.params = f"({xs} : ℝ)"
        self.ctx = f"∀ {xs} : ℝ, {nn_vars(x)} →"
        self.assumptions = [f"h{i}" for i in range(p.n)]
        self.h = " ".join(self.assumptions)
        self.facts = []
        self.free = (
            "("
            + "+".join(f"{_real(v)}*{t}" for t, v in zip(x[:-1], p.weights[:-1], strict=True))
            + ")"
        )
        self.lines = [
            f"def rawN {self.params} := {polynomial(p.pair[0])}\n",
            f"def rawD {self.params} := {polynomial(p.pair[1])}\n",
        ]
        self.raw = quotient(("rawN", "rawD"), xs)

    def fact(self, name, claim, body):
        self.facts.append((name, claim))
        self.lines.append(f"theorem {name} : {claim} := by\n  " + "\n  ".join(body) + "\n")

    def denominator(self):
        p = self.p
        a = self.r["denominator"]
        if a["status"] != "proved":
            pt = a.get("point", [1] * p.n)
            args = " ".join(map(str, pt))
            val = _real(value(p.pair[1], pt))
            claim = f"rawD {args} = {val}"
            if "point" in a:
                claim += (
                    f" ∧ {val} ≤ 0 ∧ "
                    + " ∧ ".join(f"0 ≤ {_real(x)}" for x in pt)
                    + " ∧ 0 < "
                    + "+".join(map(_real, pt))
                )
            self.fact("sample", claim, ["norm_num [rawD]"])
            return False
        self.lines.append(cone(p.n, p.degree, "Den", p.pair[1], a["tree"], strict=True))
        self.fact("den", f"{self.ctx} 0 < rawD {self.args}", ["exact proofDen"])
        return True

    def exclusions(self):
        for i, a in enumerate(self.r["trace"]):
            result = a["result"]
            if result["status"] != "counterexample":
                continue
            pt = result["point"]
            u = self.p.coeff(a["weights"])
            s = sum(c * x for c, x in zip(self.p.weights[:-1], pt[:-1], strict=True))
            va = [k * s for k in u] + [pt[-1]]
            raw = quotient(("rawN", "rawD"), " ".join(map(_real, pt)))
            on = quotient(("rawN", "rawD"), " ".join(map(_real, va)))
            test = f"{on} < {raw}" if self.p.sign == 1 else f"{raw} < {on}"
            self.fact("excluded" + str(i), test, ["norm_num [rawN,rawD]"])

    def optimal(self, w):
        p = self.p
        x = self.args
        s = self.free
        e = self.x[-1]
        alloc = p.coeff(w["weights"])
        u = " ".join(f"({_real(v)}*s)" for v in alloc) + " e"
        v = [f"({_real(c)}*s)" for c in alloc] + ["e"]
        for k, row in zip(("secN", "secD"), w["section"], strict=True):
            self.lines.append(f"def {k} (x0 x1 : ℝ) := {polynomial(unpack(row))}\n")
        for k, row in zip(("curveN", "curveD"), w["curve"], strict=True):
            self.lines.append(f"def {k} (d e : ℝ) := {curve_form(row)}\n")
        total = "(" + "s+" + _real(p.weights[-1]) + "*e)"
        self.fact(
            "formula",
            f"∀ s e : ℝ, secN s e = curveN {total} e ∧ secD s e = curveD {total} e",
            [
                "intro s e",
                "constructor",
                "· unfold secN curveN; ring",
                "· unfold secD curveD; ring",
            ],
        )
        self.fact(
            "sectionEq",
            f"∀ s e : ℝ, rawN {u} = secN s e ∧ rawD {u} = secD s e ∧ "
            + "+".join(f"{_real(k)}*{a}" for k, a in zip(p.weights[:-1], v[:-1], strict=True))
            + " = s",
            ["intro s e", "unfold rawN rawD secN secD", "refine ⟨?_,?_,?_⟩ <;> ring"],
        )
        pos = " ".join(["(by positivity)"] * p.n)
        self.fact(
            "sectionPositive",
            "∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e",
            ["intro s e hs he h", "rw [←(sectionEq s e).2.1]", f"apply den {u} {pos}", "linarith"],
        )
        self.fact(
            "attained",
            "∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ "
            + " ".join(self.x[:-1])
            + " : ℝ, "
            + " ∧ ".join("0 ≤ " + a for a in self.x[:-1])
            + f" ∧ {s} = s ∧ rawN "
            + " ".join(self.x[:-1])
            + " e / rawD "
            + " ".join(self.x[:-1])
            + " e = secN s e / secD s e",
            [
                "intro s e hs he hn",
                "refine ⟨"
                + ", ".join(v[:-1])
                + ", "
                + ", ".join(["by positivity"] * (p.n - 1))
                + ", ?_, ?_⟩",
                "· exact (sectionEq s e).2.2",
                "· rw [(sectionEq s e).1,(sectionEq s e).2.1]",
            ],
        )
        tree = self.r["trace"][-1]["result"]["tree"]
        degree = self.r["trace"][-1]["degree"]
        self.lines.append(cone(p.n, degree, "Gap", unpack(w["difference"]), tree))
        sec = f"secN {s} {e} / secD {s} {e}"
        compare = f"{self.raw} ≤ {sec}" if p.sign > 0 else f"{sec} ≤ {self.raw}"
        h = "dx ds" if p.sign > 0 else "ds dx"
        self.fact(
            "optimal",
            f"{self.ctx} {compare}",
            [
                f"intro {x} {self.h} hn",
                f"have dx := den {x} {self.h} hn",
                f"have ds := sectionPositive {s} {e} (by positivity) {self.assumptions[-1]} (by linarith)",
                (
                    f"have ok := mul_nonneg (proofGap {x} {self.h}) dx.le"
                    if degree == p.degree
                    else f"have ok := proofGap {x} {self.h}"
                ),
                f"rw [div_le_div_iff₀ {h}]",
                "unfold rawN secD secN rawD",
                ("unfold fGap rawD at ok" if degree == p.degree else "unfold fGap at ok"),
                "linear_combination ok",
            ],
        )
        self.monotone(w["monotonicity"])

    def monotone(self, a):
        tag = a["status"]
        if tag == "uncertified":
            return
        if tag == "nonmonotone":
            for key, rel in (("rise", "<"), ("fall", ">")):
                i, j, m, n = a["examples"][key]
                self.fact(
                    key,
                    f"({_real(j)})*{m} < {_real(i)}*{n} ∧ secN {i} {j} / secD {i} {j} {rel} secN {m} {n} / secD {m} {n}",
                    ["norm_num [secN,secD]"],
                )
            return
        same = tag == "constant"
        falling = tag == "nonincreasing"
        if not same:
            f = {m: v if falling else -v for m, v in unpack(a["form"]).items()}
            self.lines.append(cone(4, 2 * self.p.degree - 2, "Slope", f, a[tag]["tree"]))
        rel = "=" if same else "≥" if falling else "≤"
        claim = f"∀ s e t f : ℝ, 0≤s → 0≤e → 0<s+e → 0≤t → 0≤f → 0<t+f → e*t ≤ s*f → secN s e / secD s e {rel} secN t f / secD t f"
        proof = [
            "intro s e t f hs he hx ht hf hy h",
            "have a := sectionPositive s e hs he hx",
            "have b := sectionPositive t f ht hf hy",
        ]
        if same:
            proof += ["rw [div_eq_div_iff a.ne' b.ne']", "unfold secN secD", "ring"]
        else:
            proof += [
                f"rw [{('ge_iff_le,div_le_div_iff₀ b a' if falling else 'div_le_div_iff₀ a b')}]",
                "have ok := mul_nonneg (proofSlope s e t f hs he ht hf) (sub_nonneg.mpr h)",
                "unfold secN secD",
                "unfold fSlope at ok",
                "linear_combination ok",
            ]
        self.fact("monotonicity", claim, proof)

    def finish(self):
        if self.denominator():
            self.exclusions()
            if self.r["winner"]:
                self.optimal(self.r["winner"])
            if self.r["input"]["mode"] == "model":
                code, facts = bound(self.r)
                self.lines.append(code)
                self.facts.extend(facts)
        self.lines.append(
            "theorem constraints :\n    "
            + " ∧\n    ".join(f"({v})" for _, v in self.facts)
            + " :=\n  "
            + packed([k for k, _ in self.facts])
            + "\n"
        )
        return "\n".join(self.lines)


def certificate(r):
    tradeoff.audit(r)
    return (
        "-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.\n"
        "import PhysicsCAS.Tradeoff\n\nnoncomputable section\nnamespace Generated\n"
        "set_option maxHeartbeats 16000000\nset_option maxRecDepth 24000\nset_option linter.unusedVariables false\n\n"
        + Proof(r).finish()
        + "\nend Generated\n\n#print axioms Generated.constraints\n"
        + "".join(f"#print axioms {s}\n" for s in LEMMAS)
    )
