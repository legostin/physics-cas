"""Generate sparse positive spectra and test them against every reading."""

from dataclasses import dataclass
from itertools import combinations

import sympy as sp

from . import cone, envelope, mixture_face
from .contrast import Limit
from .exchange import FORMAT, Run
from .layered import _number, _row, _rows, decay
from .synthesis import vector
from .validated import ONE, ZERO, Interval, Unresolved
from .yukawa import _absolute, point, render

Q = sp.Rational
SLACK = Q(1, 10**10)


@dataclass(frozen=True)
class Problem:
    rows: tuple
    times: tuple
    mass: Q
    low: Q
    high: Q
    profiles: tuple
    probes: tuple
    support: tuple
    target: Q
    steps: int

    def outside(self, m):
        return m <= self.low or m >= self.high


def parse(spec):
    required = {"samples", "rate", "window", "caps"}
    if (
        not isinstance(spec, dict)
        or not required <= set(spec)
        or (set(spec) - required - {"profiles", "probes", "target", "steps", "support"})
    ):
        raise ValueError("Для mixtures нужны samples, rate, window и caps")
    rows = tuple(_rows(spec["samples"], 3, 4, 32))
    times = tuple(t - rows[0][0] for t, _, _ in rows)
    low, high = _row(spec["window"], 2)
    mass = _number(spec["rate"])
    if (
        not 0 < low < mass < high
        or sorted(set(times)) != list(times)
        or any(e < 0 for _, _, e in rows)
    ):
        raise ValueError("Проверьте порядок точек, допуски и окно вокруг rate")
    support = _row(spec["support"], 2) if "support" in spec else ()
    if support and not 0 < support[0] < low < high < support[1]:
        raise ValueError("Нужен положительный интервал support, строго содержащий window")
    profiles = tuple(_rows(spec.get("profiles", []), len(rows), 0, 6))
    probes = tuple(_rows(spec.get("probes", []), 2, 0, 24))
    if len({t for t, _ in probes}) != len(probes) or any(
        t < rows[0][0] or e < 0 for t, e in probes
    ):
        raise ValueError("Для будущих проб нужны разные точки не левее начала и допуски")
    raw = spec["caps"]
    if not isinstance(raw, list) or not 1 <= len(raw) <= 10:
        raise ValueError("Укажите от 1 до 10 ограничений caps")
    caps = tuple(None if v == "free" else _number(v) for v in raw)
    if len(set(caps)) != len(caps) or any(v is not None and v < 0 for v in caps):
        raise ValueError("Укажите различные неотрицательные пределы или free")
    target = _number(spec.get("target", "0"))
    steps = spec.get("steps", 32)
    if type(steps) is not int or not 1 <= steps <= 96 or target < 0:
        raise ValueError("Допустимо от 1 до 96 итераций и неотрицательная цель")
    return Problem(rows, times, mass, low, high, profiles, probes, support, target, steps), caps


def _round(x, digits=20):
    return sp.floor(Q(x) * 10**digits + sp.S.Half) / 10**digits


def _response(m, t):
    lo, hi = decay(m * t).rational()
    return _round((lo + hi) / 2)


def _master(p, rates, cap, tighten=0):
    """This auxiliary LP proposes directions. Neither bound trusts its mesh."""
    n = len(p.rows)
    end = p.times[-1]
    size = len(p.profiles) + int(cap is not None)
    bounds = [sign * y + (1 - tighten) * e for sign in (1, -1) for _, y, e in p.rows]
    bounds += [1] * len(p.profiles)
    if cap is not None:
        bounds.append(cap)
    cols, rewards, keys = [], [], []

    def add(name, row, cost=0, index=None, signed=False):
        for sign in (1, -1) if signed else (1,):
            tail = [int(i == index) for i in range(size)]
            cols.append([sign * v for v in row] + [-sign * v for v in row] + tail)
            rewards.append(sign * cost)
            keys.append((name, sign))

    add("offset", [1] * n, signed=True)
    for i, row in enumerate(p.profiles):
        add(("profile", i), row, index=i, signed=True)
    line = [_response(p.mass, t) for t in p.times]
    if cap is None:
        # In the closure, a signed line and its first derivative are free.
        add("line", line, signed=True)
        add("tangent", [a * t for a, t in zip(line, p.times, strict=True)], signed=True)
    else:
        add("vector", [-v for v in line], index=size - 1)
    if not p.support:
        add("slow", [1 - t / end for t in p.times], 1)
        add("fast", [1] + [0] * (n - 1), 1)
    for m in rates:
        values = [_response(m, t) for t in p.times]
        add(m, values, 1 - values[-1] if p.outside(m) else 0)
    sol = cone.maximize(cols, bounds, rewards)
    weights = {}
    if sol.feasible:
        for (key, sign), x in zip(keys, sol.x, strict=True):
            if x:
                weights[key] = weights.get(key, 0) + sign * Q(x)
    raw = tuple(Q(sol.prices[i] - sol.prices[n + i]) for i in range(n))
    return sol, weights, raw


@dataclass(frozen=True)
class Model:
    modes: tuple
    vector: Q
    offset: Q
    systematics: tuple

    def signal(self, p, t):
        value = -(point(self.vector) * decay(p.mass * t))
        for m, w in self.modes:
            value += point(w) * decay(m * t)
        return value

    def validate(self, p, cap):
        if (
            self.vector < 0
            or (cap is not None and self.vector > cap)
            or any(
                m <= 0 or w <= 0 or (p.support and not p.support[0] <= m <= p.support[1])
                for m, w in self.modes
            )
            or any(abs(z) > 1 for z in self.systematics)
        ):
            raise Unresolved("Недопустимые параметры модели")
        predictions = []
        for i, (t, (_, y, e)) in enumerate(zip(p.times, p.rows, strict=True)):
            drift = sum(
                (z * f[i] for z, f in zip(self.systematics, p.profiles, strict=True)), self.offset
            )
            obs = self.signal(p, t) + point(drift)
            lo, hi = obs.rational()
            if lo < y - e or hi > y + e:
                raise Unresolved("Не подтверждено попадание во все полосы")
            predictions.append(render(obs))
        drop = sum(
            (point(w) * (ONE + -decay(m * p.times[-1])) for m, w in self.modes if p.outside(m)),
            ZERO,
        )
        return {
            "modes": [{"rate": str(m), "weight": str(w)} for m, w in self.modes],
            "vector": str(self.vector),
            "offset": str(self.offset),
            "profile_weights": vector(self.systematics),
            "readings": predictions,
            "drop": render(drop),
        }


def _finite(p, weights):
    """Replace endpoint and tangent directions by actual, finite exponentials."""
    eps = Q(1, 10**14)
    a = {key: _round(v) for key, v in weights.items()}
    w = {m: v for m, v in a.items() if isinstance(m, sp.Rational) and v}
    offset = a.get("offset", sp.S.Zero)
    v = a.get("vector", sp.S.Zero) - a.get("line", sp.S.Zero)
    if b := a.get("tangent"):
        delta = eps * min(1 / p.times[-1], p.mass - p.low, p.high - p.mass)
        m = p.mass - sp.sign(b) * delta
        strength = abs(b) / delta
        w[m] = w.get(m, 0) + strength
        v += strength
    if v < 0:
        w[p.mass] = w.get(p.mass, 0) - v
        v = sp.S.Zero
    if slow := a.get("slow"):
        m = eps * min(p.low, 1 / p.times[-1])
        strength = slow / (p.times[-1] * m)
        offset += slow - strength
        w[m] = w.get(m, 0) + strength
    if fast := a.get("fast"):
        m = max(p.high, 80 / p.times[1])
        w[m] = w.get(m, 0) + fast
    z = tuple(a.get(("profile", i), sp.S.Zero) for i in range(len(p.profiles)))
    return Model(tuple(sorted(w.items())), v, offset, z)


def _search(p, cap):
    rates = [p.low, p.high, *p.support]
    if cap is not None:
        rates.append(p.mass)
    result = {"cap": "free" if cap is None else str(cap), "trace": [], "status": "UNRESOLVED"}
    best = None
    lower = None
    for _ in range(p.steps):
        try:
            sol, weights, raw = _master(p, rates, cap)
        except (Limit, Unresolved) as err:
            result["reason"] = str(err)
            break
        step = {"master": "FEASIBLE" if sol.feasible else "EMPTY"}
        result["trace"].append(step)
        if sol.feasible:
            for tighten in (0, SLACK, 100 * SLACK):
                if tighten:
                    tighter, weights, _ = _master(p, rates, cap, tighten)
                    if not tighter.feasible:
                        continue
                candidate = _finite(p, weights)
                try:
                    fit = candidate.validate(p, cap)
                except Unresolved:
                    continue
                score = Q(fit["drop"][0])
                if lower is None or score > lower:
                    best, lower = candidate, score
                    result.update(witness=fit, status="WITNESS")
                break
        try:
            cert = envelope.certify(p, raw, cap, sol.feasible, SLACK)
        except Unresolved as err:
            result["reason"] = str(err)
            break
        if cert.violation is not None:
            if cert.violation in rates:
                result["reason"] = "Нужно повысить точность конечной задачи"
                break
            step["add_rate"] = str(cert.violation)
            rates.append(cert.violation)
            continue
        upper = cert.bound.rational()[1]
        if lower is not None and ((sol.feasible and lower > upper) or upper < 0):
            raise ArithmeticError("Сертификат противоречит проверенной модели")
        if upper < 0:
            result.update(
                status="REJECTED",
                certificate=envelope.evidence(cert),
                objective="drop" if sol.feasible else "zero",
            )
        elif sol.feasible:
            result.update(
                status="BRACKETED" if best is not None else "UPPER_ONLY",
                upper=str(upper),
                certificate=envelope.evidence(cert),
                objective="drop",
            )
        break
    else:
        result["reason"] = "Исчерпан бюджет порождения мод"
    if result["status"] == "REJECTED" or ("upper" in result and Q(result["upper"]) < p.target):
        result["target"] = "EXCLUDED"
    elif lower is not None and lower >= p.target:
        result["target"] = "ATTAINABLE"
    else:
        result["target"] = "UNRESOLVED"
    return result, best


def _blend(left, right, share):
    def mix(x, y):
        return x + share * (y - x)

    a, b = map(dict, (left.modes, right.modes))
    modes = [(m, mix(a.get(m, 0), b.get(m, 0))) for m in sorted(a.keys() | b.keys())]
    return Model(
        tuple((m, w) for m, w in modes if w),
        mix(left.vector, right.vector),
        mix(left.offset, right.offset),
        tuple(map(mix, left.systematics, right.systematics)),
    )


def _threshold(p, results, models):
    """Invert the certificate in the compensating amplitude. Interpolate
    feasible spectra, then recheck the entire blended witness from scratch.
    """
    if p.target <= 0:
        return None
    lower = sp.S.Zero
    source = None
    feasible = []
    for case in results:
        key = case["cap"]
        if "witness" in case:
            feasible.append((models[key], Q(case["witness"]["drop"][0])))
        if case.get("objective") != "drop" or key == "free":
            continue
        cert = case["certificate"]

        weights = [Interval(point(Q(x)).lo, point(Q(y)).hi) for x, y in cert["weights"]]
        line = sum((a * decay(t * p.mass) for a, t in zip(weights, p.times, strict=True)), ZERO)
        l, u = line.rational()
        cost = Q(cert["budget"][1]) - Q(key) * max(0, l)
        if cost < p.target and u > 0:
            candidate = (p.target - cost) / u
            if candidate > lower:
                lower, source = candidate, key
    out = {"lower": str(lower), "source": source}
    for model, score in feasible:
        if score < p.target:
            continue
        for left, value in feasible:
            if left.vector < model.vector and value < p.target:
                share = min(sp.S.One, (p.target - value) / (score - value) + Q(1, 10**13))
                candidate = _blend(left, model, share)
            else:
                candidate = model
            if "upper" in out and candidate.vector >= Q(out["upper"]):
                continue
            try:
                witness = candidate.validate(p, None)
            except Unresolved:
                continue
            if Q(witness["drop"][0]) >= p.target:
                if candidate.vector < lower:
                    raise ArithmeticError("Противоречие при вычислении порога")
                out.update(upper=str(candidate.vector), witness=witness)
    return out


def _compare(p, models):
    """A new run with its own unknown baseline. Only compare actual witnesses."""
    predictions = {
        name: [model.signal(p, t - p.rows[0][0]) for t, _ in p.probes]
        for name, model in models.items()
    }
    pairs = []
    for a, b in combinations(predictions, 2):
        deltas = [x + -y for x, y in zip(predictions[a], predictions[b], strict=True)]
        options = []
        for i, j in combinations(range(len(p.probes)), 2):
            x, e = p.probes[i]
            y, f = p.probes[j]
            diff = _absolute(deltas[i] + -deltas[j])
            margin = diff.rational()[0] - 2 * (e + f)
            options.append((margin, x, y, diff))
        if options:
            margin, x, y, diff = max(options, key=lambda o: o[0])
            pairs.append(
                {
                    "models": [a, b],
                    "points": vector([x, y]),
                    "delta": render(diff),
                    "margin": str(margin),
                    "separated": bool(margin > 0),
                }
            )
    return pairs


def solve(data):
    if set(data) != {"mixtures"}:
        raise ValueError("Для mixtures нужен отдельный эксперимент")
    p, caps = parse(data["mixtures"])
    results, models = [], {}
    for cap in caps:
        try:
            item, model = _search(p, cap)
        except (Limit, Unresolved) as ex:
            item = {
                "cap": "free" if cap is None else str(cap),
                "status": "UNRESOLVED",
                "target": "UNRESOLVED",
                "reason": str(ex),
            }
            model = None
        if model is not None:
            models[item["cap"]] = model
        results.append(item)
    report = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "input": data,
        "mixtures": {"cases": results, "comparisons": _compare(p, models)},
    }
    if threshold := _threshold(p, results, models):
        if exact := mixture_face.recognize(p, results, threshold):
            threshold["attained"] = exact
        report["mixtures"]["threshold"] = threshold
    from .mixtures_lean import proof

    return Run(report, proof(p, report["mixtures"]))


def summary(report):
    for case in report["mixtures"]["cases"]:
        print("Предел компенсации ·", case["cap"], "·", case["status"], "· цель", case["target"])
        if "witness" in case:
            print("  Модель даёт ≈", sp.N(Q(case["witness"]["drop"][0]), 11))
        if "upper" in case:
            print("  Верхняя граница ≈", sp.N(Q(case["upper"]), 11))
    if threshold := report["mixtures"].get("threshold"):
        if exact := threshold.get("attained"):
            print("Достижимый минимум ≈", sp.N(Q(exact["minimum"][1]), 14))
        print("Порог компенсации · нижняя оценка ≈", sp.N(Q(threshold["lower"]), 12))
        if "upper" in threshold:
            print("  Достижимо при ≈", sp.N(Q(threshold["upper"]), 12))
    for pair in report["mixtures"]["comparisons"]:
        if pair["separated"]:
            print("Пара моделей", pair["models"], "· различающие пробы", pair["points"])
