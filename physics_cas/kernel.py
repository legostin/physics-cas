"""Screen scale laws using slope and branch data. Synthesize a positive density."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise
from math import comb, factorial, prod

from .cone import maximize
from .continuation import grammar, integer
from .layered import _number, _row
from .probes import _list
from .relation_audit import check, inspect
from .relation_fit import Band, fit
from .scale_laws import Observation
from .synthesis import vector


@dataclass(frozen=True)
class Density:
    coefficients: tuple
    scale: Q = Q(1)

    @property
    def powers(self):
        return tuple(i + 1 for i, c in enumerate(self.coefficients) if c)

    def residues(self):
        for j in self.powers:
            yield j, self.coefficients[j - 1] / j

    def moment(self, k):
        return self.scale**k * sum(c / (i + k + 1) for i, c in enumerate(self.coefficients))


def _beta(a, b):
    return Q(factorial(a) * factorial(b), factorial(a + b + 1))


def _quadrature(n, a, b, lo, hi, saved):
    """A lower or upper mean bound for *every* nonnegative polynomial
    of degree ≤ n with the specified endpoint factors. Equality of moments
    is exact. Failure to find a certificate on these nodes is inconclusive.
    """
    if n < a + b:
        return {"degree": n, "kind": "ENDPOINTS"}
    size = n - a - b + 1
    moments = [_beta(a + k, b) for k in range(size + 1)]
    nodes = [Q(i, 24) for i in range(25)]
    if saved is not None:
        cert = saved["previous"]
        if cert is None:
            return None
        lower = cert["kind"] == "LOWER"
        m = Q(cert["bound"])
        check(cert["degree"] == n and (m > hi if lower else cert["kind"] == "UPPER" and m < lo))
        pairs = [(Q(x), Q(w)) for x, w in cert["nodes"]]
        check(all(0 <= x <= 1 and w > 0 for x, w in pairs))
        for k in range(size):
            rhs = moments[k + 1] - m * moments[k]
            check(sum(w * x**k for x, w in pairs) == (rhs if lower else -rhs))
        return cert

    def equations(v):
        return tuple(v) + tuple(-x for x in v)

    cols = [equations([x**k for k in range(size)]) for x in nodes] + [equations(moments[:-1])]
    for side in ("LOWER", "UPPER"):
        rhs = moments[1:] if side == "LOWER" else [x - y for x, y in pairwise(moments)]
        sol = maximize(cols, equations(rhs), [0] * len(nodes) + [1])
        if not sol.feasible:
            continue
        m = sol.value if side == "LOWER" else 1 - sol.value
        if (side == "LOWER" and m > hi) or (side == "UPPER" and m < lo):
            return {
                "degree": n,
                "kind": side,
                "bound": str(m),
                "nodes": [vector([u, w]) for u, w in zip(nodes, sol.x[:-1], strict=True) if w],
            }
    return None


def polynomial(s, delta, a, limit, low, central, high, saved=None):
    if s > 1 or delta.denominator != 1 or delta < 1:
        return {"status": "INCOMPATIBLE_ENDPOINTS"}
    # A(x) = integral_0^1 K(v) F(s v x) dv. Vanishing of order b
    # at v=1 adds b+1 to the exponent of the discontinuity.
    b = int(delta) - 1
    lo, mid, hi = low / s, central / s, high / s
    for n in range(a + b, limit + 1):
        p, q = Q(a + 1, n + 2), Q(n - b + 1, n + 2)
        if q < lo or p > hi or (p == hi and p != q):
            continue
        lower, upper = max(p, lo), min(q, hi)
        mean = mid if lower <= mid <= upper else (lower + upper) / 2
        if mean == p < q:
            mean = (lower + upper) / 2
        frac = Q(1) if p == q else (mean - p) / (q - p)
        coeff = [Q(0)] * (n + 1)
        pieces = []
        for i, weight in ((a, 1 - frac), (n - b, frac)):
            if weight:
                k = weight / _beta(i, n - i)
                pieces.append([i, n - i, str(k)])
                for j in range(n - i + 1):
                    coeff[i + j] += (-1) ** j * comb(n - i, j) * k
        while not coeff[-1]:
            coeff.pop()
        degree = len(coeff) - 1
        kernel = Density(tuple(coeff), s)
        if kernel.moment(0) != 1 or kernel.moment(1) != s * mean:
            raise ArithmeticError("Нарушена нормировка плотности")
        cert = _quadrature(degree - 1, a, b, lo, hi, saved)
        return {
            "status": "MINIMUM" if cert else "WITNESS",
            "degree": degree,
            "vanishing": [a, b],
            "parts": pieces,
            "coefficients": vector(coeff),
            "moments": vector(kernel.moment(i) for i in range(3)),
            "scale": str(s),
            "previous": cert,
        }
    cert = _quadrature(limit, a, b, lo, hi, saved)
    return {"status": "EXCLUDED" if cert else "UNRESOLVED", "previous": cert}


def _forecast(width, law, rows, x, steps, proof, saved=None):
    """Feasibility bisection in each direction. Save both terminal certificates."""
    edges = {}
    for side in ("low", "high"):

        def data_at(v, side=side):
            band = Band(Observation(True, x), *((Q(0), v) if side == "low" else (v, Q(1))), ())
            return [*rows, band]

        outside, inside = (Q(0), Q(1)) if side == "low" else (Q(1), Q(0))
        if saved is not None:
            edge = saved[side]
            bound = Q(edge["outer"])
            check(0 <= bound <= 1)
            if edge["exclusion"] is None:
                check(bound == outside)
            else:
                check(edge["exclusion"]["status"] == "EXCLUDED")
                inspect(width, [law], data_at(bound), [], edge["exclusion"])
            if edge["witness"] is None:
                check(edge["inner"] is None)
            else:
                v = Q(edge["inner"])
                check(0 <= v <= 1 and edge["witness"]["status"] == "WITNESS")
                inspect(width, [law], data_at(v), [], edge["witness"])
            edges[side] = edge
            continue
        bad = good = None
        for _ in range(steps):
            v = (outside + inside) / 2
            data = data_at(v)
            result = fit(width, [law], data)
            if result["status"] == "WITNESS":
                inside, good = v, (result, data)
            elif result["status"] == "EXCLUDED":
                outside, bad = v, (result, data)
            else:
                break
        for entry in (bad, good):
            if entry and proof is not None:
                proof.record(entry[0], [law], entry[1], [])
        edges[side] = {
            "outer": str(outside),
            "exclusion": bad[0] if bad else None,
            "inner": str(inside) if good else None,
            "witness": good[0] if good else None,
        }
    return edges


def _compare(width, law, rows, predictions, proof, saved=None):
    """Compare marginal bands. With each reading omitted, ask whether the
    predicted value can enter the benchmark band at the selected point.
    """
    slope = rows[1]
    bands = {}
    for key, edges in predictions.items():
        x = Q(key)
        lo, hi = 1 / (1 + slope.high * x), 1 / (1 + slope.low * x)
        gap = max(Q(0), Q(edges["low"]["outer"]) - hi, lo - Q(edges["high"]["outer"]))
        bands[key] = {"band": vector((lo, hi)), "gap": str(gap)}
    best = max(bands, key=lambda k: Q(bands[k]["gap"]))
    out = {"monopole": bands, "selected": None}
    if not Q(bands[best]["gap"]):
        return out
    out["selected"] = best
    band = Band(Observation(True, Q(best)), *map(Q, bands[best]["band"]), ())
    omissions = []
    for j in range(2, len(rows)):
        trial = [*rows[:j], *rows[j + 1 :], band]
        if saved is None:
            decision = fit(width, [law], trial)
        else:
            decision = saved["omit_reading"][j - 2]
            inspect(width, [law], trial, [], decision)
        if proof is not None:
            proof.record(decision, [law], trial, [])
        omissions.append(decision)
    out["omit_reading"] = omissions
    return out


def synthesize(spec, proof=None, saved=None):
    keys = {"threshold_ratio", "orders", "slopes"}
    if not isinstance(spec, dict) or not keys <= set(spec) <= keys | {
        "depth",
        "averages",
        "denominator",
        "small",
        "degree",
        "readings",
        "queries",
        "steps",
        "benchmark",
    }:
        raise ValueError("Проверьте поля kernel")
    scale = Q(_number(spec["threshold_ratio"]))
    alpha, beta = map(Q, _row(spec["orders"], 2))
    slopes = [tuple(map(Q, _row(row, 3))) for row in _list(spec["slopes"], 2, 2)]
    if (
        scale <= 0
        or alpha <= 0
        or beta <= 0
        or alpha.denominator == 1
        or beta.denominator == 1
        or any(not 0 < l <= v <= h for l, v, h in slopes)
    ):
        raise ValueError("Проверьте пороги, нецелые порядки и наклоны")
    (fl, f, fh), (al, a, ah) = slopes
    low, central, high = al / fh, a / f, ah / fl
    small = integer(spec, "small", 1, 0, 6)
    degree = integer(spec, "degree", 8, 0, 10)
    variants = {}
    for law in grammar(spec):
        moment = law.moment(1)
        reason = []
        if law.scale != scale:
            reason.append("CUT")
        if beta - len(law.powers) != alpha:
            reason.append("ORDER")
        if not low <= moment <= high:
            reason.append("SLOPE")
        leading = prod((i - beta) / j for i, j in enumerate(law.powers))
        variants[law.name()] = {
            "scale": str(law.scale),
            "averages": list(law.powers),
            "inverse_order": str(beta - len(law.powers)),
            "leading": str(leading),
            "moment": str(moment),
            "rejected_by": reason,
        }
    result = polynomial(
        scale,
        beta - alpha,
        small,
        degree,
        low,
        central,
        high,
        None if saved is None else saved["polynomial"],
    )
    out = {
        "ratio": vector([low, central, high]),
        "programs": variants,
        "compatible": [k for k, v in variants.items() if not v["rejected_by"]],
        "polynomial": result,
    }
    if proof is not None:
        proof.kernel(scale, alpha, beta, slopes, out)
    rows = [
        Band(Observation(target, None), l, h, ())
        for target, (l, _, h) in zip((False, True), slopes, strict=True)
    ]
    width = Q(1)
    for raw in _list(spec.get("readings", []), 0, 32):
        _list(raw, 4, 4)
        x, l, h = map(Q, _row(raw[1:], 3))
        if raw[0] not in ("F", "A") or x < 0 or l > h:
            raise ValueError("Проверьте измерение")
        rows.append(Band(Observation(raw[0] == "A", x), l, h, ()))
        width = max(width, x)
    queries = tuple(Q(_number(v)) for v in _list(spec.get("queries", []), 0, 5))
    if any(x <= 0 for x in queries) or len(set(queries)) != len(queries):
        raise ValueError("Нужны разные положительные аргументы")
    if "benchmark" in spec and (spec["benchmark"] != "monopole" or not queries):
        raise ValueError("Для сравнения нужны benchmark = 'monopole' и queries")
    width = max([width, *queries])
    steps = integer(spec, "steps", 10, 1, 18)
    if "coefficients" in result:
        kernel = Density(tuple(map(Q, result["coefficients"])), scale)
        if saved is None:
            answer = fit(width, [kernel], rows)
        else:
            answer = saved["fit"]
            inspect(width, [kernel], rows, [], answer)
        out["fit"] = answer
        out["width"] = str(width)
        if proof is not None:
            proof.record(answer, [kernel], rows, [])
        if answer["status"] == "WITNESS":
            out["predictions"] = {
                str(x): _forecast(
                    width,
                    kernel,
                    rows,
                    x,
                    steps,
                    proof,
                    None if saved is None else saved["predictions"][str(x)],
                )
                for x in queries
            }
            if "benchmark" in spec:
                out["comparison"] = _compare(
                    width,
                    kernel,
                    rows,
                    out["predictions"],
                    proof,
                    None if saved is None else saved["comparison"],
                )
    return out
