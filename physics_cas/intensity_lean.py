"""Check continuum collisions, fitted spectra and exact cancellation of quadratic terms."""

from fractions import Fraction as Q

from . import intensity
from .intensity_laws import check, components, law, settings
from .intensity_series import interpolate, spectrum
from .relation_lean import RelationProof
from .synthesis_lean import _linear, _real

LEMMAS = ("Intensity.midpoint", "Intensity.contrast", "Intensity.unique")


def term(p):
    return "(" + str(p.as_expr()).replace("**", "^") + ")"


def squared(h, m, c):
    a, b = components(h, m, c)
    return f"({term(a)}^2 + {term(b)}^2)"


def collision(proof, r):
    h, d, masses = settings(r["input"])
    left, right = (law(h, d, r["branches"][k]) for k in ("left", "right"))
    for m in masses:
        proof.claim(f"∀ t z : ℝ, {squared(h, m, left)} = {squared(h, m, right)}", "intros; ring")
    probe = r["next"]
    m, s, t = (Q(probe[k]) for k in ("mass2", "s", "t"))
    z = -s * (s + t)
    proof.claim(
        f"let t := {_real(t)}\n  let z := {_real(z)}\n  {squared(h, m, left)} ≠ {squared(h, m, right)}",
        "dsimp only\n  norm_num",
    )


def inverse(proof, r):
    spec = r["input"]
    h, d, masses = settings(spec)
    c = law(h, d, r["law"])
    for i, m in enumerate(masses):
        target = (
            interpolate(h, d, m, spec["grid"][i])
            if "grid" in spec
            else spectrum(spec["spectra"][i], h, d)
        )
        proof.claim(f"∀ t z : ℝ, {squared(h, m, c)} = {term(target)}", "intros; ring")


def packets(proof, r):
    variables = " ".join(f"z{i}" for i in range(len(r["names"])))
    for item in r["pairs"].values():
        p, q = (
            " + ".join(f"({_real(Q(a))} + {_linear(tuple(map(Q, x)))})^2" for a, *x in pol)
            for pol in item["signals"]
        )
        rhs = _linear(tuple(map(Q, item["row"])))
        proof.claim(
            f"∀ {variables} B : ℝ, ({p} + B) - ({q} + B) = {_real(Q(item['fixed']))} + {rhs}",
            "intros; ring",
        )


def certificate(report):
    r = intensity.audit(report)
    proof = RelationProof()
    check(
        r["status"] in ("affine", "ambiguous", "recovered"),
        "Экспортируются найденные пары, сигналы и восстановленные законы",
    )
    {"pairs": packets, "blind": collision, "inverse": inverse}[r["objective"]](proof, r)
    return (
        "-- Polynomial equalities after kinematic reduction. Grid conversion and search are external.\n"
        "import PhysicsCAS.Intensity\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
