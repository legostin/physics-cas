"""Certified three-radius contrasts for nonnegative mixtures of Yukawa forces."""

from functools import lru_cache
from itertools import combinations
from math import factorial

import sympy as sp

from .expressions import Expressions
from .synthesis import vector
from .synthesis_lean import _real
from .validated import ONE, Interval, Unresolved

point = Interval.point


@lru_cache(maxsize=1024)
def exponential(x):
    """Outward bounds for exp(x). Halve to [0,1], then square intervals."""
    if not isinstance(x, (int, sp.Rational)) or abs(x) > 128:
        raise ValueError("Для расчёта экспоненты нужен рациональный аргумент от −128 до 128")
    if x < 0:
        return exponential(-x).inverse()
    if x == 0:
        return ONE
    t = sp.Rational(x)
    count = 0
    while t > 1:
        count += 1
        t /= 2
    # Taylor through n. Derivative at the intermediate point is below 3.
    n = 36
    total = sp.S.One
    for j in range(n, 0, -1):
        total = 1 + t * total / j
    out = Interval(point(total).lo, point(total + sp.Rational(3, factorial(n + 1))).hi)
    for _ in range(count):
        out *= out
    return out


def render(interval):
    return vector(interval.rational())


def width(M, a, r):
    return r * r / (1 + M * r) - a * a / (1 + M * a)


def shape(M, a, r, m):
    q = (1 + m * r) * (1 + M * a) / ((1 + m * a) * (1 + M * r))
    return point(q) * exponential((M - m) * (r - a))


def gap(M, a, b, c, m):
    def slope(t):
        return (ONE + -shape(M, a, t, m)) * point(1 / width(M, a, t))

    return slope(b) + -slope(c)


def _absolute(x):
    if x.lo >= 0:
        return x
    if x.hi <= 0:
        return -x
    return Interval(0, max(x.hi, -x.lo))


def _score(M, a, b, c, low, high, err, calibration):
    u, v = 1 / width(M, a, b), 1 / width(M, a, c)
    bounds = [gap(M, a, b, c, m) for m in (low, high)]
    d = Interval(min(x.lo for x in bounds), min(x.hi for x in bounds))
    # Divide each measured residual by F_M(t) before taking the contrast.
    coefficients = [
        point(q / (1 + M * t)) * exponential(M * t) for q, t in ((u - v, a), (-u, b), (v, c))
    ]
    noise = sum(
        (
            point(e) * (x if i != 1 else -x)
            for i, (x, e) in enumerate(zip(coefficients, err, strict=True))
        ),
        point(0),
    )
    shared = sum(coefficients, point(0))
    noise += point(calibration) * _absolute(shared)
    report = {
        "radii": vector([a, b, c]),
        "edge_gaps": list(map(render, bounds)),
        "common": render(shared),
        "coefficients": list(map(render, coefficients)),
        "noise": render(noise),
    }
    if d.lo <= 0:
        return {**report, "status": "UNRESOLVED"}, None
    try:
        score = noise * d.inverse()
    except Unresolved:
        return {**report, "status": "UNRESOLVED"}, None
    return {**report, "status": "BOUNDED", "upper_weight": render(score)}, score


def offset_mimic(M, low, high, chosen, radii):
    """Fit one vector by two positive raw scalar residues and a common offset."""

    def force(m, t):
        return point(1 + m * t) * exponential(-m * t)

    def diffs(m):
        a, b, c = [force(m, t) for t in chosen]
        return a + -b, b + -c

    u, v = diffs(low)
    r, s = diffs(high)
    p, q = diffs(M)
    det = u * s + -(v * r)
    if det.lo <= 0 <= det.hi:
        return {"status": "UNRESOLVED"}
    inv = det.inverse()
    x, y = (p * s + -(q * r)) * inv, (q * u + -(p * v)) * inv
    if min(x.lo, y.lo) <= 0:
        return {"status": "UNRESOLVED"}

    def diff(t):
        return x * force(low, t) + y * force(high, t) + -force(M, t)

    shift = -diff(chosen[0])
    excess = {str(t): render(diff(t) + shift) for t in radii if t not in chosen}
    return {
        "status": "CONSTRUCTED",
        "determinant": render(det),
        "residues": [render(x), render(y)],
        "offset": render(shift),
        "other_radii": excess,
    }


def _certificate(proof, M, a, b, c, low, high):
    """Specialize the exact contrast theorem. Numerical scoring is separate."""
    M, a, b, c, l, u = map(_real, (M, a, b, c, low, high))
    args = f"{M} {a} {b} {c}"
    ra, rb, rc = [f"Spectra.reading s m w v {M} {a} {t}" for t in (a, b, c)]
    proof.claim(
        f"""∀ (s p : Finset ℕ) (m w : ℕ → ℝ) (v d : ℝ),
  (∀ i ∈ s, 0 ≤ m i) → (∀ i ∈ s, 0 ≤ w i) → p ⊆ s →
  (∀ i ∈ p, m i ≤ {l} ∨ {u} ≤ m i) →
  d ≤ Spectra.gap {args} {l} → d ≤ Spectra.gap {args} {u} →
  d * (∑ i ∈ p, w i) ≤
    ({ra} - {rb}) / Spectra.width {M} {a} {b} -
    ({ra} - {rc}) / Spectra.width {M} {a} {c}""",
        f"""intro s p m w v d hm hw sub off hl hu
  exact Spectra.tail_bound (M:={M}) (a:={a}) (b:={b}) (c:={c}) s m w v
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw p sub
    {l} {u} d (by norm_num) (by norm_num) off hl hu""",
    )
    return proof.claims[-1]


def design(spec, M, proof):
    if not isinstance(spec, dict) or set(spec) - {"calibration"} != {"radii", "errors", "window"}:
        raise ValueError("Для выбора расстояний нужны radii, errors и window")
    env = Expressions(())
    radii = env.vector(spec["radii"])
    errors = env.vector(spec["errors"], len(radii))
    calibration = env.parse(spec.get("calibration", "0"))
    low, high = env.vector(spec["window"], 2)
    if (
        not 3 <= len(radii) <= 20
        or not 0 < radii[0]
        or sorted(set(radii)) != list(radii)
        or min(errors) < 0
        or calibration < 0
        or not 0 <= low < M < high
        or high * radii[-1] > 128
    ):
        raise ValueError(
            "Проверьте расстояния по возрастанию, погрешности и границы окна вокруг массы"
        )
    a = radii[0]
    trials = []
    values = []
    for j, k in combinations(range(1, len(radii)), 2):
        check, score = _score(
            M, a, radii[j], radii[k], low, high, [errors[0], errors[j], errors[k]], calibration
        )
        trials.append(check)
        values.append(score)
    # Always compare bounds on the same near-radius weight. Keep numerical ties.
    possible = [i for i, x in enumerate(values) if x is not None]
    winner = min(possible, key=lambda i: values[i].hi) if possible else None
    contenders = [i for i, v in enumerate(values) if v is None or v.lo <= values[winner].hi]
    out = {
        "trials": trials,
        "choice": winner,
        "contenders": contenders,
        "calibration": str(calibration),
        "unique": winner is not None and len(contenders) == 1,
    }
    if winner is not None:
        _, b, c = map(sp.Rational, trials[winner]["radii"])
        out["claim"] = _certificate(proof, M, a, b, c, low, high)
        if low > 0:
            out["free_offset_control"] = offset_mimic(M, low, high, (a, b, c), radii)
        # Explicit two-radius mimic for the first two readings. Unit weight at a.
        left = shape(M, a, b, low)
        right = shape(M, a, b, high)
        if right.hi < ONE.lo and ONE.hi < left.lo:
            inv = (left + -right).inverse()
            x = (ONE + -right) * inv
            y = (left + -ONE) * inv
            residual = x * shape(M, a, c, low) + y * shape(M, a, c, high) + -ONE
            out["two_radii"] = {
                "weights": [render(x), render(y)],
                "third_normalized": render(residual),
            }
    return out
