"""Remove exponential nuisance terms and polynomial backgrounds on a grid."""

from itertools import combinations

from .layered import decay
from .synthesis import vector
from .validated import ONE, ZERO
from .yukawa import _absolute, point, render


def polynomial(roots):
    """Ascending powers of the shift. Exact roots are enclosed, never snapped."""
    coefficients = [ONE]
    for root in roots:
        coefficients = [
            a + -(root * b)
            for a, b in zip([ZERO, *coefficients], [*coefficients, ZERO], strict=True)
        ]
    return coefficients


def search(rows, rate, nuisance, degree=0):
    """Upper bound the absolute line at rows[0] for every compatible signal.

    Each row is (position, center, half-width). Responses have arbitrary
    signed amplitudes. Repeated lines are aggregated before filtering.
    """
    rates = sorted(set(nuisance))
    if type(degree) is not int or not 0 <= degree <= 4 or len(rates) > 12:
        raise ValueError("Нужна степень фона 0–4 и до 12 мешающих линий")
    if min([rate, *rates]) <= 0 or not 2 <= len(rows) <= 64:
        raise ValueError("Нужны положительные показатели и от 2 до 64 измерений")
    points = {x: (x, y, e) for x, y, e in rows}
    if sorted(points) != [r[0] for r in rows] or any(e < 0 for _, _, e in rows):
        raise ValueError("Проверьте порядок измерений и допуски")
    if rate in rates:
        return {"status": "COINCIDENT", "trials": []}, None
    trials = []
    options = []
    count = len(rates) + degree + 2
    for x, y in combinations(points, 2):
        step = y - x
        grid = [x + i * step for i in range(count)]
        if not all(z in points for z in grid):
            continue
        roots = [ONE] * (degree + 1) + [decay(step * m) for m in rates]
        coeff = polynomial(roots)
        t = decay(step * rate)
        value = ONE
        for root in roots:
            value *= t + -root
        center = noise = ZERO
        for a, z in zip(coeff, grid, strict=True):
            _, obs, err = points[z]
            center += a * point(obs - points[x][1])
            noise += _absolute(a) * point(err)
        item = {
            "positions": vector(grid),
            "coefficients": list(map(render, coeff)),
            "response": render(value),
            "center": render(center),
            "noise": render(noise),
        }
        trials.append(item)
        delta = _absolute(value)
        atten = decay((x - rows[0][0]) * rate)
        if delta.lo <= 0 or atten.lo <= 0:
            item["status"] = "UNRESOLVED"
            continue
        local = (_absolute(center) + noise) * delta.inverse()
        bound = local * atten.inverse()
        item.update(status="BOUNDED", local=render(local), at_start=render(bound))
        options.append((bound.hi, len(trials) - 1, bound))
    if not options:
        return {"status": "UNRESOLVED" if trials else "NO_GRID", "trials": trials}, None
    _, best, bound = min(options)
    return {"status": "BOUNDED", "trials": trials, "choice": best}, bound
