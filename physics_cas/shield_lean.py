"""Local tensors, finite harmonic supports and rank lower bounds checked in Lean."""

from fractions import Fraction as Q

from . import shield
from .campaign_lean import Certificates
from .shield_fourier import outer, words
from .synthesis_lean import _real

LEMMAS = tuple(
    "ShieldLaw." + s
    for s in (
        "axes",
        "pair",
        "curvature",
        "opposite",
        "squares",
        "cancel",
        "dimension",
        "defect",
        "average",
        "extend",
        "geometric",
        "phase",
        "protectedMode",
        "orthogonalModes",
        "minimum",
        "Packed.decode",
        "Packed.pairs",
        "Packed.certify",
        "norm",
        "diagonalize",
        "acceleration",
        "rotation",
        "fixed",
        "angleLimit",
    )
)


def pairs(vs):
    return "[" + ", ".join(f"({a}, {b})" for a, b in vs) + "]"


def local(proof, r):
    frame = r["frame"]
    for i, (a, b) in enumerate(r["harmonics"]):
        for j in (0, 1):
            v = r["modes"][i][j]
            proof.number(f"({a} : ℤ)*({frame[0][j]})+({b})*({frame[1][j]}) = {v}")
    for name, t in r["targets"].items():
        x, y, z = map(Q, t)
        terms = [
            f"{_real(Q(c))} * (({a})*s+({b})*t)^2"
            for (a, b), c in zip(r["modes"], r["coefficients"][name], strict=True)
        ]
        proof.claim(
            "∀ s t : ℝ, "
            + " + ".join(terms)
            + f" = {_real(x)}*s^2+2*{_real(y)}*s*t+{_real(z)}*t^2",
            "intro s t\n  ring",
        )


def discrete(proof, r):
    z = r["test"]
    d = z["degree"]
    basis = pairs(r["response"]["harmonics"])
    harmonics = tuple(map(tuple, r["response"]["harmonics"]))
    radius = max(abs(y) for _, y in harmonics)
    width = 1 + 2 * radius * (d + 1)
    offset = max(abs(x) for x, _ in harmonics) * width + radius

    def args(x):
        return (
            f"(w := {width}) (o := {offset}) (r := {radius}) (d := {x}) "
            "(h := modes) (by unfold Packed.safe; decide +kernel) "
            "(by decide +kernel) (by decide +kernel)"
        )

    cols = pairs(z["columns"])
    proof.blocks.append(
        "open ShieldLaw\nset_option maxRecDepth 12000\n"
        f"def modes : List Mode := {basis}\ndef columns : List Mode := {cols}"
    )
    proof.claim("columns.Nodup", "decide +kernel")
    proof.claim(
        f"differences modes {d} columns = true",
        f"exact Packed.pairs (l := columns) {args(d)} (by decide +kernel)",
    )
    proof.claim(
        f"∀ (n : ℕ) (f g : Mode → Fin n → ℂ) (c : ℂ), c ≠ 0 →\n  "
        "(∀ p, ∑ t, g p t * f p t = c) →\n  "
        f"(∀ p q : Mode, p ≠ q → (p.1-q.1,p.2-q.2) ∈ reach modes {d} → "
        "∑ t, g p t * f q t = 0) →\n  "
        f"{len(z['columns'])} ≤ n",
        "intro n f g c nz diag other\n  "
        f"exact ShieldLaw.minimum (h := modes) (l := columns) (d := {d}) "
        f"check{len(proof.claims) - 1} check{len(proof.claims) - 2} f g c nz diag other",
    )
    if "scheme" not in z:
        if z["status"] == "insufficient":
            proof.number(f"({z['budget']} : ℕ) < {len(z['columns'])}")
        return
    a, b, k = z["scheme"]
    if "changes" not in r["input"]:
        n = z["through"]
        pool = pairs(words(harmonics, n))
        proof.blocks.append(f"def support : List Mode := {pool}")
        proof.claim(
            f"covers modes {n} {a} {b} {k} = true",
            f"exact Packed.certify (l := support) (a := {a}) (b := {b}) (k := {k}) {args(n)} "
            "(by decide +kernel) (by decide +kernel) (by decide +kernel)",
        )
        proof.number(f"({a} : ℕ)*{b} = {z['copies']}")
        if "first" in z:
            x, y = z["first"]["harmonic"]
            proof.claim(
                f"({x},{y}) ∈ reach modes {n + 1} ∧ removes {a} {b} {k} ({x},{y}) = false",
                f"exact ⟨Packed.decode (p := ({x},{y})) {args(n + 1)} (by decide +kernel), by decide +kernel⟩",
            )
    else:
        for _, _, w in z["nodes"]:
            proof.number(f"0 ≤ {_real(Q(w))}")


def mass(proof, r):
    z = r["test"]
    if "curvatures" not in z:
        return
    frame = r["response"]["frame"]
    modes = r["response"]["harmonics"]
    for row in z["curvatures"]:
        a, b, c = map(Q, row["mean_hessian"])
        ids = [i for i, v in enumerate(row["powers"]) for _ in range(v)]
        weights = outer(modes, ids)
        terms = []
        for x, y in row["harmonics"]:
            u, v = (x * a + y * b for a, b in zip(*frame, strict=True))
            coef = Q(-weights[x, y], (-2) ** len(ids))
            terms.append(f"{_real(coef)}*(({u})*s+({v})*t)^2")
        proof.claim(
            "∀ s t : ℝ, "
            + " + ".join(terms)
            + f" = {_real(a)}*s^2+2*{_real(b)}*s*t+{_real(c)}*t^2",
            "intro s t\n  ring",
        )
        m = r["mass"]
        if m["kind"] == "fixed":
            q = Q(m["mixed_squared"])
            proof.number(
                f"({_real(a)}-{_real(c)})^2 = {_real(q)}*((({_real(a)}-{_real(c)})^2)+4*{_real(b)}^2)"
            )
            x, y = map(Q, m["axis"])
            proof.number(f"({_real(a)}-{_real(c)})*{_real(y)}=2*{_real(b)}*{_real(x)}")
    if "clock" not in r:
        return
    t = r["clock"]
    v, e, q = map(Q, (t["demand"], t["energy"], t["mixed_squared_upper"]))
    proof.number(f"{_real(v)}*{_real(e)}={_real(Q(t['turn']['curvature']))}")
    if "ratio_lower" in t and v > 1:
        f, g = map(Q, (t["factor_lower"], t["ratio_lower"]))
        proof.number(f"1+{_real(q)}*({_real(f)}^2-1) ≤ {_real(v)}^2")
        proof.number(f"{_real(g)}^2+1 ≤ 2*{_real(g)}*{_real(f)}")
    if "ratio" in t:
        cap = Q(t["ratio"])
        test = "<" if Q(t["maximum_squared"]) < v * v else "≥"
        proof.number(f"1+{_real(q)}*((({_real(cap)}+1/{_real(cap)})/2)^2-1) {test} {_real(v)}^2")
    elif q == 0 and v > 1:
        proof.number(f"{_real(e)}<{_real(Q(t['turn']['curvature']))}")


def certificate(report):
    r = shield.audit(report)
    proof = Certificates()
    local(proof, r["response"])
    discrete(proof, r)
    mass(proof, r)
    return (
        "-- Visible Hessians and orthogonality bounds. Integer harmonic tests for\n"
        "-- uniform schemes. Perturbations and the matter model are external.\n"
        "import PhysicsCAS.Shield\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {s}\n" for s in LEMMAS)
    )
