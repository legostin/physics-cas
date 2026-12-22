"""Check a relation report with no LP solver or generated code execution."""

import json
from fractions import Fraction as Q
from math import comb, prod

from .contrast import dot
from .exchange import FORMAT
from .lab import encode
from .relation_fit import compile_problem
from .relations import _read, search


def check(condition):
    if not condition:
        raise ValueError("Неверный сертификат связи двух функций")


def hinge(law, obs, h):
    """Apply each integral separately by continuity at the kink.

    On x > h the terms are h (h/x)^k. On 0 ≤ x ≤ h the slope is -m.
    No partial fraction coefficients or pricing routine are shared.
    """
    if h is None:
        return Q(int(obs.x is not None))
    if obs.target and hasattr(law, "coefficients"):
        # Integrate the polynomial density up to the hinge directly.
        if obs.x is None:
            return law.scale * sum(v / (i + 2) for i, v in enumerate(law.coefficients))
        x = obs.x * law.scale
        t = min(Q(1), h / x) if x else Q(1)
        return sum(
            v * (h * t ** (i + 1) / (i + 1) - x * t ** (i + 2) / (i + 2))
            for i, v in enumerate(law.coefficients)
        )
    m, tail = Q(1), {}
    s = law.scale if obs.target else Q(1)
    if obs.target:
        for j in law.powers:
            m *= Q(j, j + 1)
            tail = {k: v * Q(j, j - k) for k, v in tail.items()}
            tail[j] = 1 - m - sum(tail.values())
    if obs.x is None:
        return s * m
    x = s * obs.x
    return h - m * x if x <= h else h * sum(v * (h / x) ** k for k, v in tail.items())


def _witness(width, block, model):
    c = Q(model["constant"])
    profile = list(map(Q, model["profile"]))
    knots = [(Q(h), Q(p)) for h, p in model["hinges"]]
    check(c >= 0 and len(profile) == block.count and all(x >= 0 for x in profile))
    check(all(0 < h <= width and p > 0 for h, p in knots))
    predictions = [
        c * hinge(block.law, o, None) + sum(p * hinge(block.law, o, h) for h, p in knots)
        for o in block.observations
    ]
    check(predictions == [Q(1), *map(Q, model["predictions"])])
    return predictions + profile


def _cover(width, block, coeff, proof):
    costs = coeff[: len(block.observations)]
    profile = coeff[len(costs) :]
    check(profile == list(map(Q, proof["profile"])) and all(p >= 0 for p in profile))
    active = [(o, p) for o, p in zip(block.observations, costs, strict=True) if p]

    def dual(h):
        return sum(p * hinge(block.law, o, h) for o, p in active)

    check(dual(None) == Q(proof["constant"]) >= 0)
    degree = 1 + max(block.law.powers, default=0)
    start = Q(0)
    for section in proof["sections"]:
        a, b = map(Q, section["at"])
        check(a == start and b > a)
        start = b
        for o, _ in active:
            if o.x is not None:
                cut = o.x * block.law.scale if o.target else o.x
                check(not a < cut < b)
        coefficients = list(map(Q, section["controls"]))
        poly = list(map(Q, section["power"]))
        n = len(poly) - 1
        check(0 <= n <= degree and len(coefficients) == n + 1 and min(coefficients) >= 0)
        # Exact interpolation test. Every expression here has degree ≤ degree.
        for k in range(degree + 1):
            t = Q(k, degree)
            x = a + (b - a) * t
            value = sum(c * x**i for i, c in enumerate(poly))
            basis = sum(
                c * comb(n, i) * t**i * (1 - t) ** (n - i) for i, c in enumerate(coefficients)
            )
            check(value == basis == dual(x))
    check(start == width)


def _rule(questions, prices, rhs, result):
    stride = len(rhs) // 2 - len(questions)
    d = [prices[j] - prices[j + 1] for j in range(2 * stride, len(rhs), 2)]
    norm = sum(map(abs, d))
    if not norm:
        check("rule" not in result)
        return
    rule = result["rule"]
    weights = [v / norm for v in d]
    error = sum(abs(w) * e for w, (_, e) in zip(weights, questions, strict=True))
    check(weights == list(map(Q, rule["weights"])) and Q(rule["error"]) == error)
    a = -dot(prices[:stride], rhs[:stride]) / norm - error
    b = dot(prices[stride : stride * 2], rhs[stride : stride * 2]) / norm + error
    check(a == Q(rule["first_min"]) > Q(rule["second_max"]) == b)


def inspect(width, laws, readings, questions, result):
    blocks, faces, n = compile_problem(laws, readings, questions)
    status = result["status"]
    if status == "UNRESOLVED":
        check(result["reason"] in ("rounds", "sign"))
        return
    if status == "WITNESS":
        values = []
        for block, model in zip(blocks, result["models"], strict=True):
            values.extend(_witness(width, block, model))
        check(all(dot(a, values) <= b for a, b in faces))
        if questions:
            for j, (y, (_, e)) in enumerate(zip(result["common"], questions, strict=True)):
                k = 1 + len(readings) + j
                check(abs(Q(y) - values[k]) <= e and abs(Q(y) - values[n + k]) <= e)
        return
    check(status == "EXCLUDED")
    prices = [Q(0)] * len(faces)
    for j, p in result["dual"]:
        check(type(j) is int and 0 <= j < len(prices) and not prices[j] and Q(p) > 0)
        prices[j] = Q(p)
    rhs = [b for _, b in faces]
    costs = [dot(prices, col) for col in zip(*(a for a, _ in faces), strict=True)]
    check(costs == list(map(Q, result["functional"])))
    check(dot(prices, rhs) == Q(result["upper"]) < 0)
    for i, (block, proof) in enumerate(zip(blocks, result["proofs"], strict=True)):
        _cover(width, block, costs[i * n : (i + 1) * n], proof)
    if questions:
        _rule(questions, prices, rhs, result)


def _queue(out, laws):
    for law in laws:
        p = out["programs"][law.name()]
        yield p["train"]
        if "joint" in p:
            yield p["joint"]
    for t in out.get("design", {}).get("tests", []):
        yield t["fit"]
    if "challenge" in out:
        for k in out["remaining"]:
            yield out["challenge"][k]
    for _, trial in sorted(out.get("replications", {}).items()):
        for k in out["remaining"]:
            if k in trial:
                yield trial[k]["refit"]


def verify(report):
    """Rebuild grammar and plan, using only certified decisions from the file."""
    try:
        check(report["format"] == FORMAT and set(report["input"]) == {"relations"})
        spec = report["input"]["relations"]
        laws = _read(spec)[1]
        for law in laws:
            # The Taylor coefficients of the inverted pole, omitting sign
            # and scale, must cancel the full moment multiplier.
            for r in range(len(law.powers) + 1):
                coeff = sum(w * comb(r + i, i) for i, w in enumerate(law.inverse()))
                check(coeff == prod(Q(j + r, j) for j in law.powers))
        out = report["relations"]
        queue = iter(_queue(out, laws))

        def next_fit(width, models, rows, questions=()):
            result = next(queue)
            inspect(width, models, rows, questions, result)
            return result

        checked = search(spec, solver=next_fit)
        check(next(queue, None) is None and encode(out) == encode(checked))
        return report
    except (KeyError, IndexError, StopIteration, AttributeError, ZeroDivisionError) as exc:
        raise ValueError("Неполный сертификат связи двух функций") from exc


def audit(path):
    return verify(json.loads(path.read_text(encoding="utf-8")))
