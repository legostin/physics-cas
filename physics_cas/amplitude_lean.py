"""Compile Ward shifts, pole residues and factorization tests into Lean identities."""

from fractions import Fraction as Q

import sympy as sp

from . import amplitude
from .amplitude_copy import read
from .amplitude_search import F, K, P, S, T, U, atoms, check, config, search
from .amplitude_ward import A, B, C, D, W
from .expressions import Expressions
from .relation_lean import RelationProof
from .synthesis_lean import _dual, _real

LEMMAS = tuple(
    "Amplitude." + x
    for x in (
        "product",
        "distinguish",
        "recover",
        "discriminant",
        "simpleZero",
        "noPair",
        "removeFF",
        "invisible",
        "contrast",
    )
)


def term(q):
    return "(" + str(q).replace("**", "^") + ")"


def contradiction(proof, entries):
    cols = sorted({k for _, _, _, row, _ in entries for k, _ in row})
    names = " ".join(f"z{i}" for i in cols)
    labels = " ".join(f"h{i}" for i in range(len(entries)))
    clauses = []
    for _, _, _, row, b in entries:
        lhs = " + ".join(f"{_real(x)} * z{i}" for i, x in row)
        clauses.append(f"{lhs} = {_real(b)}")
    weights = [Q(r[2]) for r in entries]
    proof.claim(
        f"∀ {names} : ℝ, " + " →\n    ".join([*clauses, "(0 : ℝ) = 1"]),
        f"intro {names} {labels}\n  " + _dual(weights),
    )


def wards(proof, r):
    for trial in r["trials"]:
        if "obstruction" in trial:
            contradiction(proof, trial["obstruction"])
    if r["status"] == "excluded":
        return
    j, h, _, ratio, bose, _, _ = config(r["input"])
    check(j <= 3, "Слишком большая степень для экспорта Lean")
    z = sp.Symbol("z")
    for v in atoms().values():
        shifted = v.xreplace({A: A + z * S, B: B + z * T, W: W + z * D})
        other = v.xreplace({C: C + z * U, D: D + z * T, W: W + z * B})
        proof.claim(
            f"∀ s u a b c d w z : ℝ, {term(shifted)} = {term(v)} ∧ {term(other)} = {term(v)}",
            "intros; constructor <;> ring",
        )
    pole = r["pole"]
    lang = Expressions([P, F, K, S, U])
    ans = lang.parse(r["numerator"]).xreplace(atoms())
    for x, expected in (
        (S, U * (-U) ** pole * A**j * (C + D) ** h),
        (U, sp.Rational(ratio) * S * (-S) ** pole * (A + B) ** j * C**h),
    ):
        proof.claim(
            f"∀ s u a b c d w : ℝ, {term(ans.subs(x, 0))} = {term(expected)}", "intros; ring"
        )
    if bose:
        swapped = ans.xreplace({S: U, U: S, A: C, C: A, B: D, D: B})
        proof.claim(f"∀ s u a b c d w : ℝ, {term(swapped)} = {term(ans)}", "intros; ring")
    _, terms = search(r["input"])
    for name, mask in sorted(r["four_dimensional"]["shadows"].items()):
        delta = sum(sp.Rational(val) * terms[k] for k, val in mask.items())
        poly = sp.cancel(delta * T**pole)
        for m in r["four_dimensional"]["masses2"]:
            v = poly.subs(K, -sp.Rational(m) * F / 2)
            proof.claim(
                f"∀ s u P F K : ℝ, {term(poly.subs(F, 0))} = 0 ∧ {term(v)} = 0",
                "intros; constructor <;> ring",
            )


def factors(proof, r):
    (x, y, z), masses, _ = read(r["input"])
    if "witness" not in r:
        l = sp.cancel(-y / (S * U * T))
        m = sp.cancel(2 * z / y) if y else sp.S.Zero
        check(
            len(masses) != 1 and x == 1 and l.is_Rational and m.is_Rational and l * m != 0,
            "Нет экспорта отрицательного сертификата для этой факторизации",
        )
        proof.claim(
            "∀ a b c d : ℝ → ℝ, DifferentiableAt ℝ (fun s => a s*d s-b s*c s) 0 →\n  "
            f"(∀ s : ℝ, a s*c s = 1 ∧ a s*d s+b s*c s = s*(s+1)*{term(l)} ∧ "
            f"b s*d s = s*(s+1)*{term(l)}*{term(m)}/2) → False",
            f"intro a b c d reg h\n  exact Amplitude.noPair {term(m)} {term(l)} (by norm_num) a b c d reg h",
        )
        return
    parts = []
    lang = Expressions([S, U])
    for item in r["witness"]:
        g, f = [lang.parse(item[key]) for key in ("g", "f")]
        parts.append(K * (1 + S * U * g) + F * S * U * f)
    lhs = K**2 * x + K * F * y + F**2 * z
    rhs = parts[0] * parts[1]
    scopes = [{F: 0}, {K: -masses[0] * F / 2}] if len(masses) == 1 else [{}]
    for env in scopes:
        proof.claim(
            f"∀ s u F K : ℝ, {term(lhs.xreplace(env))} = {term(rhs.xreplace(env))}", "intros; ring"
        )


def certificate(report):
    r = amplitude.audit(report)
    proof = RelationProof()
    if r["objective"] == "measurements":
        from .resilient_lean import affine

        affine(
            proof,
            {"input": r["input"]["measurements"], "trials": r.get("tests", r["full"]["trials"])},
        )
        check(proof.claims, "Нет компилируемых границ")
    elif r["objective"] == "poles":
        wards(proof, r)
    else:
        factors(proof, r)
    return (
        "-- Compiled kinematic identities. Enumeration and tensor reduction are external.\n"
        "import PhysicsCAS.Amplitude\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
