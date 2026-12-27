"""Check interval contrasts and the erasure cover over arbitrary bad row numbers."""

from fractions import Fraction as Q

from . import budget
from .campaign_lean import Certificates
from .levels_models import number
from .synthesis_lean import _real

LEMMAS = tuple(
    "BudgetLaw." + s
    for s in (
        "secant",
        "box",
        "measured",
        "across",
        "energy",
        "harmonicFamily",
        "diagonal",
        "sharp",
        "mixedNorm",
        "waveRate",
        "waveMotion",
        "waveEnergy",
        "geometry",
        "localScale",
        "densitySI",
        "independentFamily",
        "ratio_mono",
        "noSignal",
    )
)


def cover(proof, level):
    q = level["losses"]
    lower = Q(level["lower"])
    samples = level["cover"]
    if not lower:
        return
    names = " ".join(f"b{i}" for i in range(q))
    bad = f" ({names} : ℕ)" if q else ""
    conditions = []
    sets = []
    for row in samples:
        ids, sign, *columns = row["witness"]
        signal = "f" if sign == 1 else "(fun t => -f t)"
        window = f"BudgetLaw.Window {signal} " + " ".join(_real(Q(c)) for c in columns)
        good = " ∧ ".join(f"b{i} ∉ ({ids} : List ℕ)" for i in range(q))
        sets.append(good)
        conditions.append(f"({good} →\n        {window})" if q else window)
    goal = f"∀ (f : ℝ → ℝ) (W : ℝ){bad}, BudgetLaw.Smooth f W →\n      "
    goal += " →\n      ".join([*conditions, f"{_real(lower)} ≤ W"])
    steps = [
        "intro f W "
        + (names + " " if q else "")
        + "s "
        + " ".join(f"c{i}" for i in range(len(samples)))
    ]
    if q:
        steps.extend(
            [
                "have free : " + " ∨\n      ".join(f"({h})" for h in sets) + " := by",
                "  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]",
                "  omega",
                "rcases free with " + "|".join(["h"] * len(samples)),
            ]
        )
    for i, row in enumerate(samples):
        smooth = "s" if row["witness"][1] == 1 else "(BudgetLaw.reverse s)"
        obs = f"(c{i} h)" if q else f"c{i}"
        line = f"exact BudgetLaw.across {smooth} {obs} (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])"
        steps.append(("· " if q else "") + line)
    proof.claim(goal, "\n  ".join(steps))
    return len(proof.claims) - 1, bad, names, conditions


def exclusion(proof, data, raw, norm, energy, ratio, diagonal=False):
    """Compose the derivative, energy, interval and erasure arguments in one claim."""
    j, bad, names, conditions = data
    dec = " [DecidableEq ι]" if diagonal else ""
    entry = "(e : ι → ℝ)" if diagonal else "(H : ι → ι → ℝ) (a b : ℝ)"
    H = "(BudgetLaw.diag e)" if diagonal else "H"
    read = f"(BudgetLaw.reading {H} x y d)"
    goal = f"∀ (ι : Type) [Fintype ι]{dec} (x v : ℝ → ι → ℝ) (s : ι → ℝ)\n    {entry} (y d : ℝ){bad},\n    "
    L, W, r = _real(norm), _real(energy), _real(ratio)
    hypotheses = [
        "(∀ t i, HasDerivAt (fun z => x z i) (v t i) t)",
        "(∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)",
        f"(∀ t, BudgetLaw.norm2 (v t) + BudgetLaw.stored s (x t) ≤ {W})",
    ]
    if diagonal:
        hypotheses.extend(["(∀ i, 0 ≤ s i)", f"(∀ i, |e i| ≤ {L})"])
        header, assumptions = "ι instI instD x v s e", "hs he"
    else:
        hypotheses.extend(
            [
                "0 < a",
                "a ≤ b",
                f"b ≤ {r} * a",
                "(∀ i, a^2 ≤ s i ∧ s i ≤ b^2)",
                f"BudgetLaw.Bounded H {L}",
            ]
        )
        header, assumptions = "ι instI x v s H a b", "ha hb hr hs hH"
    obs = [
        c.replace("Window f", f"Window {read}").replace("-f t", f"-{read} t") for c in conditions
    ]
    goal += " →\n    ".join([*hypotheses, *obs, "False"])
    args = " ".join(f"c{i}" for i in range(len(obs)))
    intro = f"intro {header} y d {names} hx hv hw {assumptions} {args}"
    lines = [
        intro,
        f"have data : ∀ K, BudgetLaw.Smooth {read} K → {_real(raw)} ≤ K :=",
        f"  fun K h => check{j} _ K {names} h {args}",
    ]
    if diagonal:
        lines.extend(
            [
                "have z := BudgetLaw.independentFamily y d hx hv hs (by norm_num) he hw",
                "have u := data _ z",
                "norm_num at u",
            ]
        )
    else:
        lines.extend(
            [
                "have z := BudgetLaw.harmonicFamily y d hx hv ha (ha.trans_le hb) (by norm_num) hs hH hw",
                f"exact BudgetLaw.noSignal (U := {W}) ha hb hr (by norm_num) (by norm_num) le_rfl z data",
                "  (by norm_num [BudgetLaw.factor])",
            ]
        )
    proof.claim(goal, "\n  ".join(lines))


def certificate(report):
    r = budget.audit(report)
    proof = Certificates()
    certificates = [cover(proof, level) for level in r["levels"]]
    low = Q(r["levels"][-1]["lower"])
    response = number(r["input"].get("response", 1))
    proof.number(f"{_real(low)} / {_real(response)} = {_real(low / response)}")
    if "test" in r:
        v = r["test"]
        L, g, f, k = (number(r["input"]["law"][i]) for i in ("norm", "gain", "fraction", "ratio"))
        b = Q(v["ratio_lower"] or 1)
        if v["fraction_lower"] is not None:
            proof.number(
                f"{_real(Q(v['fraction_lower']))} * {_real(g)} * {_real(L)} * {_real(Q(v['factor']))} = {_real(low / response)}"
            )
        if b > 1:
            proof.claim(
                f"BudgetLaw.factor 1 {_real(b)} * {_real(L)} * {_real(g * f)} ≤ {_real(low / response)}",
                "norm_num [BudgetLaw.factor]",
            )
        order = "<" if v["status"] == "refuted" else "≥"
        proof.claim(
            f"BudgetLaw.factor 1 {_real(k)} * {_real(L)} * {_real(g * f * response)} {order} {_real(low)}",
            "norm_num [BudgetLaw.factor]",
        )
        if v["status"] == "refuted":
            exclusion(proof, certificates[-1], low, L * response, g * f, k)
            if k == 1:
                exclusion(proof, certificates[-1], low, L * response, g * f, k, diagonal=True)
    return (
        "-- Interval heights, response factors and physical inputs are external.\n"
        "-- Each surviving window may have its own unknown time origin.\n"
        "import PhysicsCAS.Budget\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
