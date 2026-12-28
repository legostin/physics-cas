"""Produce Lean statements for discovered polynomials, spectral disks and integer gaps."""

from fractions import Fraction as Q

from . import alignment
from .alignment_spectrum import NAMES, Disk, condition, phases, predict
from .campaign_lean import Certificates
from .spectral_relations import check, polynomial_map
from .synthesis_lean import _real

LEMMAS = tuple(
    "AlignmentLaw." + k
    for k in [
        "aligned",
        "diagnose",
        "commutator",
        "rotate",
        "orthogonal",
        "geometry",
        "spectator",
        "collision",
        "phase",
        "resonance",
        "transfer",
        "point",
        "merge",
        "subtract",
        "reflect",
        "ceiling",
        "multiply",
        "away",
        "sensitive",
        "mixing",
        "gap",
        "correlation",
        "neighbours",
        "lattice",
        "two",
        "forecast",
        "phaseLock",
        "negative",
        "direction",
        "nonreal",
        "wrongSign",
        "sectionFive",
        "sectionSix",
    ]
)


def equations(proof, spec, rows):
    keys, polys, _ = polynomial_map(spec)
    zs = [f"p{i}" for i in range(len(spec["latent"]))]

    def render(poly):
        def monomial(t, c):
            parts = [f"({c}:ℂ)"]
            parts.extend(f"{z}^{n}" for z, n in zip(zs, t, strict=True) if n)
            return "*".join(parts)

        return "(" + " + ".join(monomial(t, c) for t, c in poly.terms()) + ")"

    src = {k: render(p) for k, p in zip(keys, polys, strict=True)}
    for row in rows:
        for eq in row["new"]:
            terms = ["*".join([f"({c}:ℂ)", *[src[k] for k in w]]) for c, w in eq]
            names = " ".join(zs)
            proof.claim(f"∀ {names} : ℂ, " + " + ".join(terms) + " = 0", f"intro {names}\n  ring")


def center(value):
    return f"(⟨{_real(value.re)}, {_real(value.im)}⟩ : ℂ)"


def near(key, ball):
    return f"AlignmentLaw.Near {key} {center(ball)} {_real(ball.radius)}"


def upper(x):
    return f"(AlignmentLaw.ceiling (u := {_real(x.length(True))}) (by norm_num) (by norm_num))"


def disks(proof, report):
    o = report["observation"]
    if not ("prediction" in o or "residual" in o):
        return
    data = {k: Disk.read(z) for k, z in report["input"]["readings"].items()}
    names = " ".join(NAMES)
    goal = (
        f"∀ {names} : ℂ,\n    "
        + " →\n    ".join(near(k, data[k]) for k in sorted(data))
        + " →\n    "
    )
    body = [f"intro {names} " + " ".join("h" + k for k in sorted(data))]
    memo = {}
    eq = "(by apply Complex.ext <;> norm_num)"

    def visit(z):
        if z in memo:
            return memo[z]
        if z.op == "input":
            return z.args[0], "h" + z.args[0]
        if z.op == "number":
            key = f"({z.args[0]}:ℂ)"
            return key, f"(AlignmentLaw.point {key})"
        pieces = [visit(x) for x in z.args]
        if z.op == "reflect":
            key = f"(conj {pieces[0][0]})"
            params = eq
        else:
            sign = {"merge": "+", "subtract": "-", "multiply": "*"}[z.op]
            key = f"({pieces[0][0]} {sign} {pieces[1][0]})"
            params = eq + " (by norm_num)"
            if z.op == "multiply":
                params = " ".join(upper(x.value) for x in z.args) + " " + params
        label = f"r{len(memo)}"
        hs = " ".join(h for _, h in pieces)
        body.append(
            f"have {label} : {near(key, z.value)} :=\n    AlignmentLaw.{z.op} {hs} {params}"
        )
        memo[z] = (key, label)
        return memo[z]

    if "phase_failure" in o and not Disk(*map(Q, o["residual"])).away():
        name = min(o["phase_failure"])
        root = phases(data, report["layout"]["overlap"])[name]
        expr, h = visit(root)
        if abs(root.value.im) > root.value.radius:
            goal += expr + ".im ≠ 0"
            body.append(f"exact AlignmentLaw.nonreal {h} (by norm_num)")
        else:
            goal += "0 < " + expr + ".re"
            body.append(f"exact AlignmentLaw.wrongSign {h} (by norm_num)")
    elif "residual" in o:
        root = condition(data, report["layout"]["overlap"])
        expr, h = visit(root)
        if root.value.away():
            goal += expr + " ≠ 0"
            body.append(f"exact AlignmentLaw.away {h} (by norm_num)")
        else:
            goal += near(expr, root.value)
            body.append("exact " + h)
    else:
        (target,) = o["missing"]
        (terms,) = report["library"]["aligned"][2]["new"]
        left, right, result = predict(terms, data, target)
        x, hx = visit(left)
        y, hy = visit(right)
        check(result.record() == o["prediction"][target])
        m = _real(left.value.length(False))
        goal += f"AlignmentLaw.defect {names} = 0 →\n    " + near(target, result)
        body.extend(
            [
                "intro law",
                "unfold AlignmentLaw.defect at law",
                f"have e : {x}*{target} = {y} := by linear_combination -law",
                f"exact AlignmentLaw.forecast (m := {m}) {hx} {hy} e {eq} (by norm_num)",
                f"  (by norm_num) {upper(result)} (by norm_num)",
            ]
        )
    proof.claim(goal, "\n  ".join(body))


def catalogue(proof, table):
    for z in table["profiles"].values():
        for src in z.get("sources", {}).values():
            item = src.get("first", {})
            if ns := item.get("neighbours"):
                a, b, c, d = ns
                l, h = map(Q, item["fraction_interval"])
                proof.number(
                    f"({b}:ℤ)*{c}-{a}*{d}=1 ∧ ({a}:ℝ)/{b} < {_real(l)} ∧ {_real(h)} < {c}/{d} ∧ ({b}:ℤ)+{d}={item['count']}"
                )
        if not z.get("joint"):
            continue
        joint = z["joint"]
        a, b = (_real(Q(s["coefficient_floor"])) for s in z["sources"].values())
        g, t = (_real(Q(joint[k])) for k in ("gap", "second_nonzero"))
        m = _real(Q(joint["lower"]))
        proof.claim(
            f"∀ x y r s : ℝ, {a} ≤ |x| → {b} ≤ |y| → {g} ≤ |r-s| →\n    "
            f"∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → {m} ≤ max |x*((i:ℝ)+r*j)| |y*((i:ℝ)+s*j)|",
            "intro x y r s hx hy hg i j h\n  have u := AlignmentLaw.two "
            f"(t := {t}) (by norm_num) (by norm_num) hx hy hg (by norm_num) i j h\n  "
            f"have l : {m} ≤ min {t} (max {a} {b}) := by norm_num [min_def,max_def]\n  exact l.trans u",
        )


def certificate(report):
    r = alignment.audit(report)
    proof = Certificates()
    if r["mode"] == "polynomial":
        equations(proof, r["input"], r["relations"])
        check(proof.claims, "Нет найденных тождеств для доказательства")
    else:
        equations(
            proof, alignment.hypothesis(False, r["input"].get("degree", 4)), r["library"]["aligned"]
        )
        disks(proof, r)
        if "catalogue" in r:
            catalogue(proof, r["catalogue"])
    return (
        "-- Exact polynomial and complex error bounds. Readout extraction, geometry compilation,\n"
        "-- the rank search and the continuous coefficient enclosures remain external.\n"
        "import PhysicsCAS.Alignment\nopen scoped ComplexConjugate\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
