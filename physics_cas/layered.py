"""Four separated readings of positive exponential mixtures over layered sources."""

import re
from itertools import combinations

import sympy as sp

from .exchange import FORMAT, Run
from .expressions import Expressions
from .synthesis import vector
from .validated import ONE, Interval, Unresolved
from .yukawa import _absolute, exponential, point, render

# G in SI at the nominal CODATA value. Nanometres squared and Pa -> mPa.
G = sp.Rational(667430, 10**16)
_PI_LO = sp.Rational("3.14159265358979323846264338327950288419")
PI = Interval(point(_PI_LO).lo, point(_PI_LO + sp.Rational(1, 10**38)).hi)
ZERO = point(0)


def _number(s):
    if isinstance(s, str) and re.fullmatch(r"-?[0-9]{1,12}\.[0-9]{1,30}", s):
        return sp.Rational(s)
    return Expressions(()).parse(s)


def _row(row, n):
    if not isinstance(row, list) or len(row) != n:
        raise ValueError(f"Нужна строка из {n} чисел")
    return tuple(map(_number, row))


def _rows(rows, n, minimum=1, maximum=32):
    if not isinstance(rows, list) or not minimum <= len(rows) <= maximum:
        raise ValueError(f"Нужно от {minimum} до {maximum} строк")
    return [_row(r, n) for r in rows]


def decay(x):
    """exp(-x) for nonnegative x. Bound the long tail by monotonicity."""
    if x < 0:
        raise ValueError("Отрицательная глубина слоя")
    return exponential(-x) if x <= 128 else Interval(0, exponential(-128).hi)


def _drop(t, m):
    return ONE + -decay(t * m)


def _trial(rows, M, low, high):
    _, b, c, d = [r - rows[0][0] for r, _, _ in rows]
    result = {"nm": vector([r for r, _, _ in rows]), "status": "UNRESOLVED"}

    # Compute k(t)*exp(-d*M), avoiding positive exponentials at large d*M.
    def k(t):
        return point(t) * decay(t * M) * _drop(d, M) + -(point(d) * decay(d * M) * _drop(t, M))

    try:
        scale = k(b) * k(c).inverse()

        def normalized(m):
            return (_drop(b, m) + -(scale * _drop(c, m))) * _drop(d, m).inverse()

        base = normalized(M)
        gaps = [normalized(m) + -base for m in (low, high)]
        floor = Interval(min(g.lo for g in gaps), min(g.hi for g in gaps))
        coeff = [ONE + -scale + -base, -ONE, scale, base]
        # Center around the first reading before interval operations. The
        # coefficients sum to zero exactly, even with a large common offset.
        center, noise = ZERO, ZERO
        for f, (_, y, e) in zip(coeff, rows, strict=True):
            center += f * point(y - rows[0][1])
            noise += _absolute(f) * point(e)
        upper = center + noise
        result.update(
            coefficients=list(map(render, coeff)),
            edge_gaps=list(map(render, gaps)),
            center=render(center),
            noise=render(noise),
            budget=render(upper),
        )
        if upper.hi < 0:
            return {**result, "status": "INCONSISTENT"}, None
        if floor.lo <= 0:
            return result, None
        bound = upper * floor.inverse()
        return {**result, "status": "BOUNDED", "upper_drop_mPa": render(bound)}, bound
    except Unresolved:
        return result, None


def _layers(spec, key):
    layers = _rows(spec[key], 2)
    if any(h <= 0 or rho <= 0 for h, rho in layers):
        raise ValueError("Нужны положительные толщина и плотность")
    return layers


def _factors(layers, length, radius=None):
    """Sum nested uniform bodies with signed density jumps at interfaces."""
    depth = previous = sp.S.Zero
    flat = curved = ZERO
    for h, rho in layers:
        step = point(rho - previous) * decay(depth / length)
        flat += step
        if radius is not None:
            r = radius - depth
            phi = point(r - length) + point(r + length) * decay(2 * r / length)
            curved += step * phi * point(1 / radius)
        depth += h
        previous = rho
    flat += -(point(previous) * decay(depth / length))
    return flat, curved


def _apparatus(spec, a, d, low, high, best):
    if not isinstance(spec, dict) or set(spec) != {"radius_nm", "sphere", "plate", "probe_nm"}:
        raise ValueError("Нужны radius_nm, sphere, plate и probe_nm")
    radius = _number(spec["radius_nm"])
    sphere, plate = (_layers(spec, k) for k in ("sphere", "plate"))
    if sum(h for h, _ in sphere) != radius:
        raise ValueError("Слои сферы должны в сумме давать радиус")
    probes = spec["probe_nm"]
    if not isinstance(probes, list) or not 1 <= len(probes) <= 48:
        raise ValueError("Задайте от 1 до 48 дальностей")
    values = list(map(_number, probes))
    if min(values) <= 0 or len(set(values)) != len(values):
        raise ValueError("Дальности должны быть положительными и различными")
    report = []
    for length in values:
        m = 1 / length
        off = m <= low or m >= high
        item = {"range_nm": str(length), "outside": bool(off)}
        flat, sphere_factor = _factors(sphere, length, radius)
        plate_factor, _ = _factors(plate, length)
        factor = PI * point(2 * G * length**2 / 10**15) * plate_factor * decay(a * m)
        pressure = factor * sphere_factor
        delta = pressure * _drop(d, m)
        item.update(
            near_mPa=render(pressure),
            flat_mPa=render(factor * flat),
            drop_mPa=render(delta),
            resolved=min(pressure.lo, delta.lo) > 0,
        )
        if flat.lo > 0:
            item["sphere_over_flat"] = render(sphere_factor * flat.inverse())
        if best is not None and off and delta.lo > 0:
            item["upper_alpha"] = render(best * delta.inverse())
        report.append(item)
    return report


def solve(data):
    from .layered_lean import LayerProof

    spec = data["layered"]
    if (
        set(data) != {"layered"}
        or not isinstance(spec, dict)
        or set(spec) - {"apparatus"} != {"readings", "vector_nm", "window_nm"}
    ):
        raise ValueError("Ожидается таблица layered с readings, vector_nm, window_nm")
    length = _number(spec["vector_nm"])
    short, long = _row(spec["window_nm"], 2)
    if not 0 < short < length < long:
        raise ValueError("Векторная дальность должна быть строго внутри положительного окна")
    M, low, high = 1 / length, 1 / long, 1 / short
    rows = _rows(spec["readings"], 3, 4, 24)
    distances = [r for r, _, _ in rows]
    if distances[0] <= 0 or sorted(set(distances)) != distances or any(e < 0 for _, _, e in rows):
        raise ValueError("Проверьте положительные возрастающие расстояния и допуски")
    choices = [(rows[0], x, y, rows[-1]) for x, y in combinations(rows[1:-1], 2)]
    trials, scores = zip(*(_trial(q, M, low, high) for q in choices), strict=True)
    contradictions = [i for i, t in enumerate(trials) if t["status"] == "INCONSISTENT"]
    available = [i for i, score in enumerate(scores) if score is not None]
    proof = LayerProof()
    out = {
        "trials": list(trials),
        "choice": None,
        "contradictions": contradictions,
        "status": "UNRESOLVED",
    }
    best = None
    if contradictions:
        i = contradictions[0]
        out.update(status="INCONSISTENT", claim=proof.reject(M, choices[i]))
    elif available:
        i = min(available, key=lambda j: scores[j].hi)
        best = scores[i]
        rivals = [j for j, s in enumerate(scores) if s is None or s.lo <= best.hi]
        out.update(
            status="BOUNDED",
            choice=i,
            contenders=rivals,
            unique=len(rivals) == 1,
            claim=proof.bound(M, low, high, choices[i]),
        )
    if "apparatus" in spec:
        out["probes"] = _apparatus(
            spec["apparatus"], distances[0], distances[-1] - distances[0], low, high, best
        )
    return Run({"format": FORMAT, "sympy": sp.__version__, "input": data, "layered": out}, proof)


def summary(report):
    out = report["layered"]
    print("Сфера и пластина ·", out["status"], "· четвёрок", len(out["trials"]))
    if out["contradictions"]:
        print("Несовместимые четверки ·", out["contradictions"])
    if out["choice"] is not None:
        best = out["trials"][out["choice"]]
        print("Расстояния, нм ·", best["nm"], "· единственный оптимум", out["unique"])
        print("Предел перепада вне окна, мПа ≈", sp.N(sp.Rational(best["upper_drop_mPa"][1]), 10))
    for p in out.get("probes", []):
        if "upper_alpha" in p:
            print(
                "Дальность, нм ·",
                p["range_nm"],
                "· α ≤ (округл.)",
                sp.N(sp.Rational(p["upper_alpha"][1]), 8),
            )
