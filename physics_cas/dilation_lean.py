"""Projections, rejected binary systems, scale tests and local curvature."""

from fractions import Fraction as Q

from . import dilation
from . import dilation_search as powers
from . import flux_lean as verify_flux
from .campaign_lean import Certificates
from .casimir_lean import facts
from .flux_lean import q
from .synthesis_lean import _real

LEMMAS = tuple(
    f"{group}.{name}"
    for group, names in (
        ("PowerTest", "necessary diff first eliminate extra"),
        (
            "GaugeCeiling",
            "poly slope paid below balance compactify cancellation ceiling atMinimum large twenty",
        ),
        ("ScaleOrbit", "recover volume transform restriction radial fourPowers"),
        ("ScaleStability", "linear quadratic strict sharp"),
        (
            "Dilation",
            "domain base other radialSlope balances critical pullback stationary test stability stable strip sensitivity winding floorRatio",
        ),
        ("Minimum", "growth interval isolate transverse"),
        ("GramFloor", "sum_eq gram small floor integer"),
    )
    for name in names.split()
)


def pairing(x, y):
    return " + ".join(f"{q(a)}*{q(b)}" for a, b in zip(x, y, strict=True))


def search(p, r):
    rows, m = powers.read(r["input"])
    diffs = [powers.sub(v, rows[0]) for v in rows]
    inv = r["inverse"]
    for i, k in enumerate(r["basis"][1:]):
        facts(
            p,
            [
                f"{pairing(diffs[k], col)} = {q(int(i == j))}"
                for j, col in enumerate(zip(*inv, strict=True))
            ],
        )
    for failure in r["rejected"]:
        origin = diffs[failure["row"]]
        mult = [powers.dot(origin, list(map(Q, col))) for col in zip(*inv, strict=True)]
        v = q(failure["value"])
        facts(
            p,
            [
                f"{pairing(origin, col)} = {q(a)}"
                for col, a in zip(zip(*inv, strict=True), mult, strict=True)
            ],
        )
        facts(p, [f"{pairing(mult, failure['rhs'])} = {v}", f"{v} ≠ 0 ∧ {v} ≠ 1"])
    for line in r["lines"]:
        b, c = map(q, line["roots"])
        facts(p, [f"{b} < {c}", f"{b}*{c} = {q(line['energy_coefficient'])}"])
        for i, (row, x, w) in enumerate(zip(rows, line["powers"], line["residues"], strict=True)):
            proof = [
                f"{pairing(row, line['direction'])} = {q(x)}",
                f"({q(x)}-{b})*({q(x)}-{c}) = {q(w)}",
            ]
            if i < m:
                proof.append(f"{q(x)} = {b} ∨ {q(x)} = {c}")
            facts(p, proof)
        if line["ratio_floor"] is not None:
            b, c = map(_real, line["roots"])
            a, k = map(_real, line["powers"][m : m + 2])
            v = _real(line["ratio_floor"])
            p.claim(
                f"∀ B C A K : ℝ, IsLocalMin (PowerTest.profile {b} {c} {a} {k} B C A K (PowerTest.power 0 0)) 0 →\n    0 ≤ B+C-A+K → {v}*A ≤ K",
                "intro B C A K hm he\n  apply Dilation.floorRatio hm he <;> norm_num [PowerTest.residue]",
            )


def minimum(p, r):
    row = r["row"]
    verify_flux.integers(p, row, row["fiber"])
    verify_flux.minimum(p, 0, row)
    items = []
    for name, values in r["observables"].items():
        a, b = map(q, values)
        items.extend([f"0 < {a}", f"{a} ≤ {b}"])
        if name == "ratio":
            lo = "3/4" if Q(row["energy"][0]) >= 0 else "1/15"
            items.extend([f"{lo} < {a}", f"{b} < 1"])
    facts(p, items)


def certificate(report):
    r = dilation.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 16000000\nset_option maxRecDepth 16000")
    if r["status"] == "minimum":
        minimum(p, r)
    else:
        search(p, r)
    return (
        "-- Arithmetic of scale tests and local bounds. Model translation, enumeration and enclosures are external.\n"
        "import PhysicsCAS.Dilation\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
