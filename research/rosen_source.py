"""Optional comparison to the coordinates in the published plane-wave plot.

Only read a pinned text file, without executing TeX. The local study has no
network dependency. Figure-coordinate tolerances are empirical, not rigorous.
"""

import argparse
import hashlib
import json
import math
import re
from pathlib import Path

SOURCE = "https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-III-Vacuum-waves-and-the-focusing-of-light-December-30-2026/build/main.tex"
DIGEST = "774d40d872491a0ccc9a69740deaac63b4b9bc678e2d079e4c1b01e2f12ff766"


def coordinates(data):
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("Неверная версия исходного текста")
    section = data.decode().split(r"\label{sec:plane}", 1)[1].split(r"\label{fig:plane}", 1)[0]
    plots = re.findall(r"plot coordinates \{([^}]*)\}", section)
    pts = [
        [(float(x), float(y)) for x, y in re.findall(r"\(([\d.]+),([\d.]+)\)", block)]
        for block in plots
    ]
    if list(map(len, pts)) != [401, 51, 401, 51]:
        raise ValueError("Изменилось число точек")
    return pts


def integrate(n, steps=32):
    """Solve a'' = -cos²(nu) a with I' = exp(-2w)/a². Return J and J'."""
    h = 1.8 / (400 * steps)
    state = (1.0, 0.0, 0.0)

    def rhs(t, x):
        a, b, _ = x
        return b, -(math.cos(n * t) ** 2) * a, math.exp(-2 * math.sin(n * t) / n) / a**2

    def advance(k, mult):
        return tuple(x + mult * h * v for x, v in zip(state, k, strict=True))

    result = []
    for i in range(400 * steps + 1):
        t = i * h
        if i % steps == 0:
            a, b, integral = state
            radius = a * math.exp(math.sin(n * t) / n)
            j = radius * integral
            result.append((j, j * (b / a + math.cos(n * t)) + 1 / radius))
        k1 = rhs(t, state)
        k2 = rhs(t + h / 2, advance(k1, 0.5))
        k3 = rhs(t + h / 2, advance(k2, 0.5))
        k4 = rhs(t + h, advance(k3, 1))
        state = advance(
            [p + 2 * q + 2 * r + s for p, q, r, s in zip(k1, k2, k3, k4, strict=True)], 1 / 6
        )
    return result


def reference(t):
    return math.sqrt(2) * math.sin(t / math.sqrt(2)), math.cos(t / math.sqrt(2))


def compare(data):
    plots = coordinates(data)
    fine = integrate(32)
    coarse = integrate(32, 16)
    dy = []
    dx = []
    for k, plot in enumerate(plots):
        err = []
        for i, (x, y) in enumerate(plot):
            r = i / (len(plot) - 1)
            dx.append(abs(x - 5.75 * r))
            v = reference(r * 1.8) if k % 2 else fine[i]
            expected = 3.25 * v[0] / 1.5 if k < 2 else 3.25 * (v[1] + 1.2) / 3.3
            err.append(abs(y - expected))
        dy.append(max(err))
    convergence = max(
        abs(a - b) for p, q in zip(fine, coarse, strict=True) for a, b in zip(p, q, strict=True)
    )
    if max(*dy, max(dx)) > 5.01e-5 or convergence > 1e-9:
        raise ValueError("Расхождение превышает ожидаемую точность")
    return {
        "source": SOURCE + "#L258-L534",
        "sha256": DIGEST,
        "frequency": 32,
        "points": list(map(len, plots)),
        "max_x_error_plot_units": f"{max(dx):.4e}",
        "max_y_error_plot_units": [f"{y:.4e}" for y in dy],
        "grid_doubling_max_change": f"{convergence:.3e}",
        "scope": "Numerical check of the four curves in the plane-wave example only.",
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    print(json.dumps(compare(p.parse_args().source.read_bytes()), indent=2))
