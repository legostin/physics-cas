"""Exact cancellation loci and finite-resolution windows in one parameter."""

import sympy as sp
from sympy.matrices.normalforms import invariant_factors

from .bands import ONE, ZERO
from .quadratic import value
from .synthesis import vector
from .synthesis_lean import _real


def _ranks(a, b, joint):
    return {"scalar": a, "vector": b, "joint": joint, "common": a + b - joint}


def matching(scalar, vector_basis, x):
    """Rank of the common charge space, including all exceptional real values.

    Smith factors over Q[x] allow rank specialization even when a generic
    basis or a chosen pivot itself becomes singular.
    """
    matrices = (scalar, vector_basis, scalar.row_join(vector_basis))
    if x is None:
        return {"generic": _ranks(*(m.rank() for m in matrices)), "events": []}
    invariants = [
        [
            sp.Poly(f, x, domain=sp.QQ)
            for f in invariant_factors(m, domain=sp.QQ.poly_ring(x))
            if f != 0
        ]
        for m in matrices
    ]
    factors = {}
    for row in invariants:
        for polynomial in row:
            for f, _ in polynomial.factor_list()[1]:
                f = f.monic()
                factors[f.as_expr()] = f
    events = []
    for _, f in sorted(factors.items(), key=lambda t: sp.default_sort_key(t[0])):
        roots = f.real_roots()
        if roots:
            ranks = _ranks(*(sum(bool(p.rem(f)) for p in row) for row in invariants))
            events.append({"factor": str(f.as_expr()), "roots": vector(roots), **ranks})
    return {
        "generic": _ranks(*(len(seq) for seq in invariants)),
        "events": events,
        "smith": [vector([p.as_expr() for p in seq]) for seq in invariants],
    }


def _endpoint(data, index):
    if index < 0 or index >= len(data):
        return None
    (lo, hi), multiplicities = data[index]
    key = min(multiplicities)
    return {"isolate": vector([lo, hi]), "polynomial": key}


def line(polynomials, x):
    """Intersect weak polynomial inequalities on the real line.

    Joint root isolation orders arbitrarily close roots and detects common
    roots. Sweep from minus infinity with exact signs, including singletons.
    """
    polys = []
    reasons = []
    seen = set()
    for origin, p in polynomials:
        f = sp.Poly(p, x, domain=sp.QQ)
        if f.degree() <= 0 and f.LC() <= 0:
            continue
        f = f.mul_ground(1 / abs(f.LC()))
        if f not in seen:
            seen.add(f)
            polys.append(f)
            reasons.append(origin)
    record = {
        "tests": [
            {"origin": tags, "coefficients": vector(p.all_coeffs())}
            for tags, p in zip(reasons, polys, strict=True)
        ]
    }
    if any(p.degree() == 0 for p in polys):
        return {**record, "intervals": []}
    if not polys:
        return {**record, "intervals": [{"lower": None, "upper": None}]}
    roots = sp.polys.polytools.intervals(polys, eps=sp.Rational(1, 10**24))
    # A positive polynomial means a violated test.
    bad = {i for i, p in enumerate(polys) if (-1) ** p.degree() * p.LC() > 0}
    start = None if bad else -1
    intervals = []
    for i, (_, indices) in enumerate(roots):
        at_root = not bad.difference(indices)
        if at_root and start is None:
            start = i
        bad.symmetric_difference_update(j for j, m in indices.items() if m % 2)
        if bad and start is not None:
            intervals.append({"lower": _endpoint(roots, start), "upper": _endpoint(roots, i)})
            start = None
    if start is not None:
        intervals.append({"lower": _endpoint(roots, start), "upper": None})
    return {**record, "intervals": intervals}


def _singleton(proof, answer, lines, x):
    """Try to prove a rational singleton directly from the two-sector rows.

    Positive sums cancel the vector coefficient and then the quadratic
    term. Opposite linear bounds force the parameter when S+V > 0.
    """
    cells = answer["intervals"]
    if len(cells) != 1 or not cells[0]["lower"] or cells[0]["lower"] != cells[0]["upper"]:
        return
    lo, hi = cells[0]["lower"]["isolate"]
    if lo != hi:
        return
    root = sp.Rational(lo)
    rows = {key: (sp.Poly(a, x), b) for key, a, b in [*lines, ("nonnegative", ZERO, -ONE)]}
    active = []
    for item in answer["tests"]:
        tags = item["origin"]
        weights = [ONE] if len(tags) == 1 else [-rows[tags[1]][1], rows[tags[0]][1]]
        raw = sum(w * rows[t][0] for t, w in zip(tags, weights, strict=True))
        if raw.degree() in (1, 2) and raw.eval(root) == 0:
            active.append(
                (
                    raw.monic() * sp.sign(raw.LC()),
                    {t: w / abs(raw.LC()) for t, w in zip(tags, weights, strict=True)},
                )
            )
    bounds = {}

    def add(p, weights):
        if p.degree() == 1:
            bounds.setdefault(sp.sign(p.LC()), {k: w / abs(p.LC()) for k, w in weights.items()})

    for p, u in active:
        add(p, u)
        if p.degree() == 2 and p.LC() > 0:
            for q, w in active:
                if q.degree() == 2 and q.LC() < 0:
                    add(
                        p + q,
                        {t: u.get(t, ZERO) + w.get(t, ZERO) for t in rows if t in u or t in w},
                    )
                if len(bounds) == 2:
                    break
        if len(bounds) == 2:
            break
    if len(bounds) != 2:
        return
    pos = next(t for t, (a, b) in rows.items() if b > 0)
    used = list(dict.fromkeys([pos, *bounds[1], *bounds[-1]]))

    def condition(t):
        a, b = rows[t]
        poly = " + ".join(f"{_real(c)} * k^{i}" for (i,), c in a.terms())
        return f"({poly}) * s + {_real(b)} * v ≤ 0"

    def combine(sign):
        return "linear_combination " + " + ".join(
            f"{_real(w)} * h{used.index(t)}" for t, w in bounds[sign].items()
        )

    hyp = " →\n  ".join(map(condition, used))
    args = " ".join(f"h{i}" for i in range(len(used)))
    proof.claim(
        f"∀ k s v : ℝ, 0 ≤ s → 0 < s + v → {hyp} → k = {_real(root)}",
        f"""intro k s v hs ht {args}
  have hpos : 0 < s := by
    rcases hs.eq_or_lt with h | h
    · rw [← h] at ht h0
      linarith only [ht, h0]
    · exact h
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ hpos
    {combine(1)}
  · apply le_of_mul_le_mul_right _ hpos
    {combine(-1)}""",
    )
    answer["singleton_proof"] = {
        "claim": proof.claims[-1],
        "value": lo,
        "weights": {
            str(sign): {key: str(w) for key, w in row.items()} for sign, row in bounds.items()
        },
    }


def windows(readings, scalar, vector_basis, x, thresholds, proof=None):
    """For one scalar and one vector charge, eliminate the intensity ratio.

    Each sector may contain any number of fields along the same charge.
    Threshold None asks for an unlimited ray. A finite threshold asks if
    the supremum is at least that large, allowing approach to a boundary.
    """
    if scalar.cols != 1 or vector_basis.cols != 1:
        raise ValueError("Для интервалов нужны по одному скалярному и векторному направлению")
    rows = []
    for r in readings:
        bounds = (r.base - r.lo, r.hi - r.base)
        if min(bounds) <= 0:
            raise ValueError("Для интервалов параметра нужен фон строго внутри всех полос")
        for i, (s, v, b) in enumerate(
            zip(r.forms("scalar"), r.forms("vector"), bounds, strict=True)
        ):
            rows.append(
                (r.name + ("_lo" if i == 0 else "_hi"), value(s, scalar), value(v, vector_basis), b)
            )
    result = {}
    for strength in [None, *thresholds]:
        scale = ZERO if strength is None else ONE / strength
        lines = [(name, sp.expand(s - b * scale), v - b * scale) for name, s, v, b in rows]
        extra = {
            "rows": {
                name: {"scalar": vector(sp.Poly(a, x).all_coeffs()), "vector": str(b)}
                for name, a, b in lines
            }
        }
        if all(b <= 0 for _, _, b in lines):
            answer = {"pure_vector": True, **line([], x)}
        else:
            lower = [("nonnegative", ZERO, -ONE), *((name, a, b) for name, a, b in lines if b < 0)]
            tests = [([name], a) for name, a, b in lines if b == 0]
            for tag, a, b in lines:
                if b > 0:
                    tests.extend(([tag, label], b * c - d * a) for label, c, d in lower)
            answer = {"pure_vector": False, **line(tests, x)}
            if proof is not None:
                _singleton(proof, answer, lines, x)
        result["unbounded" if strength is None else str(strength)] = {**extra, **answer}
    return result
