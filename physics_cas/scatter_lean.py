"""Verify identical lossless spectra and the selected calibrated interval tests."""

from fractions import Fraction as Q

from .drive_models import check
from .enclose_family import Band
from .power_rule_lean import positive
from .relation_lean import RelationProof
from .response_lean import poly
from .scatter import read
from .scatter_flux import polynomial, surface
from .scatter_inverse import lift, u, x
from .scatter_stress import difference
from .synthesis_lean import _real

LEMMAS = tuple(
    "Scatter." + key
    for key in (
        "interface",
        "balance",
        "strip",
        "recover",
        "shorter",
        "independent",
        "interpolate",
        "twoRadii",
        "metric",
        "boundary",
        "dual",
        "window",
    )
)


def form(f):
    return poly(f, (u,))


def lossless(proof, r):
    info = r["inverse"]
    n = info["order"]
    J = polynomial(list(map(Q, info["inverse_transmission"])), x)
    k = Q(info["throughput"])
    for side, f in (("left", J - 1), ("denominator", J)):
        target = form(k * lift(f, n).as_expr())
        checked = set()
        for m in r["models"].values():
            a = tuple(map(Q, m[side]))
            if a in checked:
                continue
            checked.add(a)
            first = form(polynomial(a, u))
            second = form(polynomial(a[::-1], u))
            proof.claim(f"∀ z0 : ℝ, {first} * {second} = {target}", "intro z0\n  ring")


def interval(proof, model, point, forecast):
    channel, v, box, e, _ = point
    f = surface(tuple(map(Q, model["interfaces"])), channel, v)
    L, H = map(Q, forecast["range"])
    lo, hi = map(Q, forecast["outer"])
    if box.lo == box.hi:
        y = f.value((box.lo,))
        check(y == L == H)
        proof.claim(
            f"∀ y : ℝ, |y-{_real(y)}| ≤ {_real(e)} → {_real(lo)} ≤ y ∧ y ≤ {_real(hi)}",
            "intro y h\n  obtain ⟨a,b⟩ := abs_le.mp h\n  constructor\n  · linear_combination a\n  · linear_combination b",
        )
        return
    A = sum(a * u**j for (j,), a, _ in f.powers)
    D = sum(d * u**j for (j,), _, d in f.powers)
    lower = min(f.controls((box,))[1])
    check(lower > 0)
    goal = (
        f"∀ z0 y : ℝ, {_real(box.lo)} ≤ z0 → z0 ≤ {_real(box.hi)} →\n  "
        f"|y-{form(A)}/{form(D)}| ≤ {_real(e)} → {_real(lo)} ≤ y ∧ y ≤ {_real(hi)}"
    )
    steps = ["intro z0 y l0 h0 hy"]
    for name, expr in (("safe", D - lower), ("low", A - L * D), ("high", H * D - A)):
        steps.append(f"have {name} : 0 ≤ {form(expr)} := by")
        steps.extend("  " + line for line in positive(expr, (u,), (box,), (A, D)))
    steps.extend(
        [
            f"have hd : 0 < {form(D)} := by",
            f"  have hpos : (0:ℝ) < {_real(lower)} := by norm_num",
            "  linear_combination safe + hpos",
            f"have hl : 0 ≤ {form(A)}-{_real(L)}*{form(D)} := by linear_combination low",
            f"have hh : 0 ≤ {_real(H)}*{form(D)}-{form(A)} := by linear_combination high",
            "obtain ⟨a,b⟩ := Scatter.window hd hl hh hy",
            "constructor",
            "· linear_combination a",
            "· linear_combination b",
        ]
    )
    proof.claim(goal, "\n  ".join(steps))


def stress_claims(proof, p, r):
    for name, record in r.get("stress", {}).items():
        model = r["models"][name]
        if record["status"] == "overlap_everywhere":
            num, den = difference(tuple(map(Q, model["interfaces"])), p.sweep[0])
            for j in (-1, 0):
                box = Band(Q(j), Q(j + 1))
                for sign in (-1, 1):
                    h = 2 * p.stress * den + sign * num
                    lhs = poly(den, (x,))
                    rhs = poly(sign * num, (x,))
                    goal = f"∀ z0 : ℝ, {_real(box.lo)} ≤ z0 → z0 ≤ {_real(box.hi)} → 0 < {lhs} → -{_real(2 * p.stress)} ≤ {rhs}/{lhs}"
                    steps = [
                        "intro z0 l0 h0 hd",
                        "apply (le_div_iff₀ hd).mpr",
                        f"have pos : 0 ≤ {poly(h, (x,))} := by",
                    ]
                    steps.extend("  " + v for v in positive(h, (x,), (box,), (num, den)))
                    steps.append("linear_combination pos")
                    proof.claim(goal, "\n  ".join(steps))
        for key in record["experiment"]["selected"]:
            left = record["forecasts"]["profile"][key]
            right = record["forecasts"]["reversed"][key]
            rev = {"interfaces": model["interfaces"][::-1]}
            interval(proof, model, p.points[key], left)
            interval(proof, rev, p.points[key], right)
            a, b = sorted([Band.parse(row["outer"]) for row in (left, right)], key=lambda v: v.lo)
            check(a.hi < b.lo)
            proof.claim(f"{_real(a.hi)} < {_real(b.lo)}", "norm_num")


def certificate(r):
    check(r["models"], "Нет точного профиля для проверки")
    p = read(r["input"])
    proof = RelationProof()
    lossless(proof, r)
    stress_claims(proof, p, r)
    plan = r["plan"]
    facts = set()
    for key in plan["selected"]:
        for name in plan["active"]:
            forecast = r["forecasts"][name][key]
            interval(proof, r["models"][name], p.points[key], forecast)
            if key in p.opened:
                band = Band.parse(forecast["outer"])
                y = p.opened[key]
                if y < band.lo:
                    facts.add((y, band.lo))
                if y > band.hi:
                    facts.add((band.hi, y))
    for name, item in plan["pairs"].items():
        if item["status"] != "separated":
            continue
        key = item["probe"]
        a, b = sorted(
            (Band.parse(r["forecasts"][m][key]["outer"]) for m in name.split("|")),
            key=lambda v: v.lo,
        )
        check(a.hi < b.lo)
        facts.add((a.hi, b.lo))
    for l, h in sorted(facts):
        proof.claim(f"{_real(l)} < {_real(h)}", "norm_num")
    return (
        "-- Power factor identities, selected intervals and strict gaps.\n"
        "-- Physical reduction, profile enumeration and plan selection are external.\n"
        "import PhysicsCAS.Scatter\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
