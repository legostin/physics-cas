"""Kernel proofs for rational box conflicts and constructive interpolation."""

from fractions import Fraction as Q

from . import flux_lean as fl
from . import isotone
from .campaign_lean import Certificates
from .casimir_lean import facts
from .flux_lean import q

LEMMAS = tuple(
    f"{group}.{name}"
    for group, names in (
        (
            "IsotoneFit",
            "extension ratio output chooseStrict chooseBoxes boxes sandwich before exclude excludeRelative interpolate",
        ),
        ("Minimum", "growth interval isolate transverse"),
        ("GramFloor", "sum_eq gram small floor integer"),
    )
    for name in names.split()
)


def matrix(rows):
    return fl.matrix([[q(v) for v in row] for row in rows])


def exclude(p, r):
    n = len(r["observations"])
    for side, name in enumerate(("low", "high")):
        values = matrix([[v[side] for v in row] for row in r["observations"]])
        p.blocks.append(f"def {name} : Fin {n} → Fin 3 → ℚ :=\n  {values}")
    for pos, name in enumerate(("leftRow", "rightRow")):
        a, b, c, d = (
            r["orientations"][key]["obstruction"]["pair"][pos] for key in ("++", "+-", "-+", "--")
        )
        p.blocks.append(
            f"def {name} (s t : Bool) : Fin {n} :=\n"
            f"  if s then (if t then {a} else {b}) else (if t then {c} else {d})"
        )
    boundary = Q(r["joint"][0])
    # If disagreement vanishes *at* the boundary, take a certified
    # point strictly below it. For a zero obstruction all pairs are closed.
    radius = boundary * (1 - Q(1, 10**10)) if r["union"]["attained"] else boundary
    p.blocks.append(f"def safe : ℚ := {q(radius)}")
    p.claim(
        f"∀ a v : Fin {n} → Fin 3 → ℝ,\n"
        "    (∀ i k, (low i k:ℝ) ≤ a i k ∧ a i k ≤ (high i k:ℝ)) →\n"
        "    (∀ i k, a i k*(1-safe) ≤ v i k ∧ v i k ≤ a i k*(1+safe)) →\n"
        "    ¬ ∃ s t f, IsotoneFit.Law s t f ∧ ∀ i, f (v i 0) (v i 1) = v i 2",
        "exact IsotoneFit.excludeRelative low high safe leftRow rightRow\n"
        "    (by decide +kernel) (by decide +kernel)",
    )


def obstruction(p, r):
    for sign, item in r["orientations"].items():
        if "obstruction" not in item:
            continue
        w = item["obstruction"]
        a, b = (r["observations"][i] for i in w["pair"])
        t = q(w["radius"])
        checks = []
        for k, s in enumerate(sign):
            u, v = (a[k], b[k]) if s == "+" else (b[k], a[k])
            checks.append(f"{q(u[1])}*(1+{t}) ≤ {q(v[0])}*(1-{t})")
        op = "<" if w["closed"] else "="
        checks.append(f"{q(b[-1][1])}*(1+{t}) {op} {q(a[-1][0])}*(1-{t})")
        facts(p, checks)
    if len(r["observations"][0]) == 3 and r["status"] == "excluded":
        exclude(p, r)


def upper(p, r):
    t = r["intersection"]["fit"]
    rows, sg = t["rows"], t["direction"]
    rad = q(t["radius"])
    n, d = len(rows), len(sg)
    xs = matrix(
        [[Q(v) if s == "+" else -Q(v) for v, s in zip(row[:-1], sg, strict=True)] for row in rows]
    )
    ys = "![" + ",".join(q(row[-1]) for row in rows) + "]"
    p.blocks.append(f"def signedInput : Fin {n} → Fin {d} → ℚ :=\n  {xs}")
    p.blocks.append(f"def fitted : Fin {n} → ℚ :=\n  {ys}")
    p.claim(
        f"∃ f : (Fin {d} → ℝ) → ℝ, Monotone f ∧\n"
        "    ∀ i, f (fun k => (signedInput i k:ℝ)) = (fitted i:ℝ)",
        "exact IsotoneFit.interpolate signedInput fitted (by decide +kernel)",
    )
    checks = [f"0 ≤ {rad} ∧ {rad} < 1"]
    for i, (row, vals) in enumerate(zip(r["observations"], rows, strict=True)):
        for k, ((lo, hi), v) in enumerate(zip(row, vals, strict=True)):
            point = (
                f"fitted {i}" if k == d else ("-" if sg[k] == "-" else "") + f"signedInput {i} {k}"
            )
            checks.extend(
                [
                    f"0 < {q(lo)} ∧ {q(lo)} ≤ {q(hi)}",
                    f"{point} = {q(v)}",
                    f"{q(hi)}*(1-{rad}) ≤ {q(v)}",
                    f"{q(v)} ≤ {q(lo)}*(1+{rad})",
                ]
            )
    for start in range(0, len(checks), 48):
        facts(p, checks[start : start + 48])


def certificate(report):
    r = isotone.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 48000000\nset_option maxRecDepth 24000")
    if "minima" in r:
        fl.minimum(p, 0, r["reference"])
        for i, row in enumerate(r["minima"], 1):
            fl.integers(p, row, row["fiber"])
            fl.minimum(p, i, row)
    obstruction(p, r)
    upper(p, r)
    return (
        "-- Certified interpolation of the fitted table and rational pair conditions.\n"
        "-- Interval evaluation of the physical model and proposal search are external.\n"
        "import PhysicsCAS.Isotone\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
