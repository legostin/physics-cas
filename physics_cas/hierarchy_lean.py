"""Real-valued dual lower certificates and composition with the oscillator theorems."""

from fractions import Fraction as Q

from . import budget_lean, hierarchy
from .campaign_lean import Certificates
from .levels_models import number
from .synthesis_lean import _real

LEMMAS = tuple(
    "HierarchyLaw." + n
    for n in (
        "pair",
        "nonnegative",
        "scale",
        "cross",
        "expand",
        "amplitude",
        "ratio",
        "necessary",
        "oscillator",
        "combined",
        "blocks",
        "turn",
        "flat",
        "zero",
    )
) + ("BudgetLaw.harmonicFamily", "BudgetLaw.across")


def real(x):
    return _real(Q(x))


def assumption(c, jump):
    return f"HierarchyLaw.Contrast f {real(c.gap)} {jump if c.cross else '(0 : ℝ)'} {real(c.first)} {real(c.last)}"


def positive(proof, cuts, entry, jump):
    amp = entry["amplitude"]
    k = entry["losses"]
    value = Q(amp["lower"])
    if not value:
        return None
    bad = " ".join(f"b{i}" for i in range(k))
    decl = f" ({bad} : ℕ)" if k else ""
    conditions = []
    branches = []
    for name, field in (("positive", 1), ("negative", 2)):
        guards = []
        cases = []
        for w in amp["sides"][name]["cover"]:
            guard = " ∧ ".join(f"b{i} ∉ ({w['ids']} : List ℕ)" for i in range(k))
            guards.append(guard)
            facts = []
            for ix, _ in w["support"]:
                h = assumption(cuts[ix], jump)
                ci = f"c{len(conditions)}"
                conditions.append(f"({guard} → {h})" if k else h)
                term = f"({ci} h)" if k else ci
                facts.append(f"(HierarchyLaw.pair env {term}).{field} hd")
            cases.append("linarith only [hd, " + ", ".join(facts) + "]")
        if k:
            branches.extend(
                [
                    "· have free : " + " ∨ ".join(f"({z})" for z in guards) + " := by",
                    "    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]",
                    "    omega",
                    "  rcases free with " + "|".join("h" for _ in guards),
                ]
            )
            branches.extend("  · " + case for case in cases)
        else:
            branches.append("· " + cases[0])
    goal = f"∀ (f : ℝ → ℝ) (d M : ℝ){decl}, HierarchyLaw.Envelope f d M →\n    "
    goal += " →\n    ".join([*conditions, f"{real(value)} ≤ M"])
    args = " ".join(f"c{i}" for i in range(len(conditions)))
    proof.claim(
        goal,
        "\n  ".join([f"intro f d M {bad} env {args}", "rcases le_total 0 d with hd|hd", *branches]),
    )
    return len(proof.claims) - 1, conditions


def threshold(proof, cuts, capacity, entry):
    """A pair of necessary inequalities for any, even unbounded, calibration diameter."""
    if entry.get("minimum") == "0":
        return
    goal = (
        "∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d " + real(capacity) + " →\n    "
    )
    cond = []
    steps = []
    for name, field in (("positive", 1), ("negative", 2)):
        side = entry["sides"][name]
        w = side["steps"][-2 if side["status"] == "attained" else -1]
        facts = []
        for ix, _ in w["support"]:
            term = f"c{len(cond)}"
            cond.append(assumption(cuts[ix], "J"))
            facts.append(f"(HierarchyLaw.pair env {term}).{field} hd")
        steps.append("· linarith only [hj, hd, " + ", ".join(facts) + "]")
    target = "False" if entry["status"] == "impossible" else real(entry["minimum"]) + " ≤ J"
    goal += " →\n    ".join([*cond, target])
    args = " ".join(f"c{i}" for i in range(len(cond)))
    proof.claim(
        goal, "\n  ".join([f"intro f d J hj env {args}", "rcases le_total 0 d with hd|hd", *steps])
    )


def exclude(proof, entry, am, bend, law, z):
    a, b = real(entry["amplitude"]["lower"]), real(entry["curvature"]["lower"])
    norm = real(z["norm"])
    w = real(number(law["gain"]) * number(law["fraction"]))
    g, e, t = (real(number(v)) for v in (law.get("spread", 1), law.get("leak", 0), law["period"]))
    if not Q(z["energy"]):
        proof.claim(
            f"∀ a r : ℝ, 0 < a → 1 ≤ r → 2*a^2*r*{a} ≤ 0*({g}+{e}*r) → 2*r*{b} ≤ (1+r^2)*0 → False",
            "intro a r ha hr u v\n  exact HierarchyLaw.zero ha hr (by norm_num) u v",
        )
        return
    k = real(z["curvature_ratio"])
    q = entry["losses"]
    bad = " ".join(f"b{i}" for i in range(q))
    decl = f" ({bad} : ℕ)" if q else ""
    read = "(BudgetLaw.reading H x m d)"
    goal = (
        "∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ) (H : ι → ι → ℝ) "
        f"(a c r m d : ℝ){decl},\n    "
    )
    base = [
        "(∀ t i, HasDerivAt (fun z => x z i) (v t i) t)",
        "(∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)",
        "0 < a",
        "a ≤ c",
        "1 ≤ r",
        f"r*a ≤ {g}*c",
        f"2*Real.pi ≤ a*{t}",
        "(∀ i, a^2 ≤ s i ∧ s i ≤ (r*a)^2)",
        f"BudgetLaw.Bounded H {norm}",
        f"(∀ t, BudgetLaw.norm2 (v t)+BudgetLaw.stored s (x t) ≤ {w})",
        f"(∀ t, HierarchyLaw.Split H (x t) a c {norm} {w} {e})",
    ]
    ac = [s.replace("Contrast f", f"Contrast {read}") for s in am[1]]
    bc = (
        [s.replace("Window f", f"Window {read}").replace("-f t", f"-{read} t") for s in bend[-1]]
        if bend
        else []
    )
    goal += " →\n    ".join([*base, *ac, *bc, "False"])
    xs = " ".join(f"p{i}" for i in range(len(ac)))
    ys = " ".join(f"q{i}" for i in range(len(bc)))
    steps = [
        f"intro ι instI x v s H a c r m d {bad} hx hv ha hc hr hb ht hs hn hw hf {xs} {ys}".rstrip(),
        f"have am : ∀ y, HierarchyLaw.Envelope {read} d y → {a} ≤ y :=",
        f"  fun y env => check{am[0]} _ d y {bad} env {xs}",
        f"have bend : ∀ y, BudgetLaw.Smooth {read} y → {b} ≤ y :=",
        f"  fun y smooth => check{bend[0]} _ y {bad} smooth {ys}"
        if bend
        else "  fun _ smooth => HierarchyLaw.flat smooth",
        f"exact HierarchyLaw.turn (k := {k}) (by norm_num) (by norm_num) (by norm_num)",
        "  (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv",
        "  ha hc hr hb (by norm_num) ht hs hn hw hf am bend",
    ]
    proof.claim(goal, "\n  ".join(steps))


def frontier(proof, cuts, paths):
    for name, field, sign in (("positive", 1, "0 ≤ d"), ("negative", 2, "d ≤ 0")):
        for item in paths[name]["facets"]:
            if not item["support"]:
                continue
            cond = []
            facts = []
            for ix, _ in item["support"]:
                term = f"c{len(cond)}"
                cond.append(assumption(cuts[ix], "J"))
                facts.append(f"(HierarchyLaw.pair env {term}).{field} hd")
            a, b = real(item["original_gap"]), real(item["credit"])
            goal = f"∀ (f : ℝ → ℝ) (d J A : ℝ), {sign} → HierarchyLaw.Envelope f d A →\n    "
            goal += " →\n    ".join([*cond, f"{a}-{b}*J ≤ 2*A"])
            args = " ".join(f"c{i}" for i in range(len(cond)))
            proof.claim(
                goal, f"intro f d J A hd env {args}\n  linarith only [hd, " + ", ".join(facts) + "]"
            )


def certificate(report):
    r = hierarchy.audit(report)
    src = r["input"]
    _, cuts, _ = hierarchy.data(src["data"])
    jump = real(0 if src["jump"] == "free" else number(src["jump"]))
    p = Certificates()
    if "frontier" in r:
        frontier(p, cuts, r["frontier"])
    for level in r["levels"]:
        am = positive(p, cuts, level, jump)
        bend = budget_lean.cover(p, level["curvature"])
        p.number("0 ≤ " + real(level["amplitude"]["lower"]))
        seen = set()
        for z in level.get("models", {}).values():
            if z["norm"] in seen:
                continue
            seen.add(z["norm"])
            if z["status"] == "refuted":
                exclude(p, level, am, bend, src["law"], z)
            if z["period_lower"] is not None and Q(z["energy"]):
                g, e = (
                    real(number(v))
                    for v in (src["law"].get("spread", 1), src["law"].get("leak", 0))
                )
                a, b = real(level["amplitude"]["lower"]), real(level["curvature"]["lower"])
                w, k, t = map(real, (z["energy"], z["curvature_ratio"], z["period_lower"]))
                p.number(f"1 ≤ {k} ∧ ({k}=1 ∨ (1+{k}^2)*{w} ≤ 2*{k}*{b})")
                p.number(f"{w}*{t}^2*({g}+{e}*{k}) ≤ 8*3.14159265358979323846^2*{a}*{k}")
    for cap, entry in r.get("calibration", {}).items():
        threshold(p, cuts, Q(cap), entry)
    return (
        "-- Composed exclusions and calibration lower bounds after application of measurement gates.\n"
        "-- Instrument and model compilation, existence of calibration witnesses and input data are external.\n"
        "import PhysicsCAS.Hierarchy\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
