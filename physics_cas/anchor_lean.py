"""Certify the rate contrasts, transfer through a signed filter and selected energy bounds."""

from fractions import Fraction as Q

from . import anchor
from .anchor_geometry import charges, compile_model
from .anchor_speed import Rate
from .binary_forms import compile_forms, corners
from .campaign_lean import Certificates
from .mirror_bounds import position
from .synthesis_lean import _real

LEMMAS = tuple(
    "AnchorLaw." + k
    for k in (
        "psd",
        "eigenBounds",
        "active",
        "repeated",
        "mixed",
        "variation",
        "mass",
        "speed",
        "weighted",
        "filtered",
        "radius",
        "strip",
        "rate",
        "both",
        "exclude",
        "required",
        "transfer",
        "duration",
        "measured",
        "limited",
    )
)


def nums(*xs):
    return " ".join(_real(Q(x)) for x in xs)


def matrices(proof, model, output):
    p = compile_model(model["geometry"], model["pair"])
    n = len(p.parameters)
    count = output["dormant"]
    for key, raw in output["profiles"].items():
        s = raw["sample"]
        signs = tuple(1 if c == "P" else -1 for c in key[3:])
        base, _, other = charges(p, model["pair"], signs)
        coeffs = compile_forms(n, [*base, (count, *other(s["axis"]))])
        i = next(
            j
            for j in range(2**n)
            if position(p, j) == {k: Q(v) for k, v in s["parameters"].items()}
        )
        m = coeffs[2 * corners(n)[i]]
        a, b, d = (Q(z, m.h) for z in (m.a, m.b, m.c))
        x, y = map(Q, s["direction"])
        value = Q(s["ratio"])
        eq = f"AnchorLaw.quad {nums(a, b, d, x, y)} = {_real(value)}*({_real(x)}^2+{_real(y)}^2)"
        proof.claim(eq + f" ∧ 0 < {_real(x)}^2+{_real(y)}^2", "norm_num [AnchorLaw.quad]")
        proof.number(f"{_real(Q(output['lower']))} ≤ {_real(value)}")
        if value <= 0:
            proof.number(f"{_real(value)} ≤ 0")


def intro_bad(q):
    names = " ".join(f"b{i}" for i in range(q))
    return (f" ({names} : ℕ)" if q else ""), names


def good(ids, q):
    return " ∧ ".join(f"b{i} ∉ ({ids} : List ℕ)" for i in range(q))


def join(assumptions, conclusion):
    return " →\n    ".join([*assumptions, conclusion])


def contrasts(proof, clock, level):
    span = nums(*clock["span"])
    q = level["losses"]
    decl, names = intro_bad(q)
    cuts, sets = [], []
    pairs = []
    for r in level["cover"]:
        clear = good(r["ids"], q)
        sets.append(clear)
        rates = []
        for which, sign in (("plus", "1"), ("minus", "(-1)")):
            a = Rate.load(r[which])
            s = f"AnchorLaw.Cut f {span} {sign} {nums(a.gap, a.short, a.long)}"
            cuts.append(f"({clear} → {s})" if q else s)
            rates.append(a.value)
        pairs.append(rates)
    lower = nums(level["lower"])
    goal = f"∀ (f : ℝ → ℝ){decl}, " + join(cuts, f"AnchorLaw.Needs f {span} {lower}")
    args = " ".join(f"c{i}" for i in range(len(cuts)))
    lines = [f"intro f {names} {args} drift K hf"]
    if q:
        lines.extend(
            [
                "have free : " + " ∨\n      ".join(f"({h})" for h in sets) + " := by",
                "  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]",
                "  omega",
                "rcases free with " + "|".join(["h"] * len(sets)),
            ]
        )
    for i, (s, t) in enumerate(pairs):
        a, b = [f"(c{j} h)" if q else f"c{j}" for j in (2 * i, 2 * i + 1)]
        step = f"exact AnchorLaw.both (s := {_real(s)}) (t := {_real(t)}) hf {a} {b} (by norm_num [AnchorLaw.Endpoint])"
        lines.append(("· " if q else "") + step)
    proof.claim(goal, "\n  ".join(lines))
    expr = "(AnchorLaw.readout x y z drift e)"
    conditions = [s.replace("Cut f", f"Cut {expr}") for s in cuts]
    return decl, names, args, conditions, f"(check{len(proof.claims) - 1} {expr} {names} {args})"


def sat_proof(proof, r, level, test, binding, *, strict):
    decl, names, args, cuts, evidence = binding
    lower, high, norm = (Q(r["law"][k]) for k in ("lower", "upper", "norm"))
    info = r["test"]
    l = Q(r["clock"]["response"]) * norm
    terms = [
        f"AnchorLaw.Positive a b d {nums(lower, high)}",
        "0 ≤ V",
        "AnchorLaw.Speed x y V",
        f"|e| ≤ {nums(l)}",
        *cuts,
    ]
    obs = [info["segments"][k] for k in test["support"]]
    terms.append(
        "("
        + " ∨\n      ".join(
            f"AnchorLaw.Report x y {nums(t['time'], t['radius'], info['variation'])} a b d {nums(t['limit'])}"
            for t in obs
        )
        + ")"
    )
    if strict:
        terms.append(f"V^2 ≤ {nums(info['budget'])}")
    conclusion = "False" if strict else f"{nums(test['anchor_lower'])} ≤ V^2"
    goal = f"∀ (x y : ℝ → ℝ) (V a b d z drift e : ℝ){decl},\n    " + join(terms, conclusion)
    lines = [
        f"intro x y V a b d z drift e {names} h hv sp he {args} sat" + (" hw" if strict else "")
    ]
    k = Q(info["variation"]) * high / lower
    if len(obs) > 1:
        lines.append("rcases sat with " + "|".join("s" for _ in obs))
    for t in obs:
        form = "limited" if strict else "measured"
        sat = "s" if len(obs) > 1 else "sat"
        suffix = " hw" if strict else ""
        step = f"exact AnchorLaw.{form} (D := {nums(t['distance'])}) (k := {nums(k)}) (T := {nums(t['buffer'])}) h hv sp he {evidence} {sat}{suffix} (by norm_num [AnchorLaw.Test, AnchorLaw.Travel])"
        lines.append(("· " if len(obs) > 1 else "") + step)
    proof.claim(goal, "\n  ".join(lines))


def mass_proof(proof, r, level, binding):
    decl, names, args, cuts, evidence = binding
    m = nums(r["test"]["floor"])
    l = nums(Q(r["clock"]["response"]) * Q(r["law"]["norm"]))
    terms = [
        "(∀ t, HasDerivAt x (u t) t)",
        "(∀ t, HasDerivAt y (v t) t)",
        f"(∀ t, u t^2+v t^2+{m}^2*(x t^2+y t^2) ≤ W)",
        f"|e| ≤ {l}",
        *cuts,
    ]
    goal = f"∀ (x y u v : ℝ → ℝ) (W z drift e : ℝ){decl},\n    " + join(
        terms, f"{nums(level['potential_lower'])} ≤ W"
    )
    lines = [
        f"intro x y u v W z drift e {names} hx hy hw he {args}",
        f"have ub := AnchorLaw.duration (m := {m}) (by norm_num) hx hy hw he {evidence}",
        "linarith only [ub]",
    ]
    proof.claim(goal, "\n  ".join(lines))


def certificate(report):
    r = anchor.audit(report)
    p = Certificates()
    g = r.get("generator")
    if g:
        matrices(p, r["input"], g)
    a, b = (Q(r["law"][k]) for k in ("lower", "upper"))
    p.number(f"{_real(a)} ≤ {_real(b)}")
    if "clock" in r:
        for q, v in enumerate(r["clock"]["levels"]):
            if not Q(v["lower"]):
                continue
            data = contrasts(p, r["clock"], v)
            if not r.get("test", {}).get("levels"):
                continue
            level = r["test"]["levels"][q]
            result = level["tests"][-1]
            if result["anchor_lower"] is not None:
                sat_proof(p, r, level, result, data, strict=False)
            if result["anchor_reject"]:
                sat_proof(p, r, level, result, data, strict=True)
            if Q(level["potential_lower"]):
                mass_proof(p, r, level, data)
                if Q(level["potential_lower"]) > Q(r["test"]["budget"]):
                    p.number(f"{nums(r['test']['budget'])} < {nums(level['potential_lower'])}")
            if result["energy_lower"] is not None:
                u = Q(r["input"]["energy"]["unit"])
                p.number(
                    f"{nums(result['fraction_lower'])} * {_real(u)} = {nums(result['energy_lower'])}"
                )
    return (
        "-- Drift cancellation, signed-filter transfer and energy thresholds use compiled bounds.\n"
        "-- Geometry assembly, Bernstein controls, instrument kernels and raw data reduction are external.\n"
        "import PhysicsCAS.Anchor\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
