"""One geometry, two off-path actions. Use floating point only for plotting."""

import json
import sys
from fractions import Fraction
from math import log2, sqrt
from pathlib import Path

from physics_cas.lab import write_file

INK, MUTE, SEA, RED, PAPER, GRID = "#162f45", "#47626f", "#006963", "#b6442c", "#fbfbf8", "#dae3e2"


def value(s):
    return float(Fraction(s))


def draw(data):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Поиск параметров связи и скорости малых волн вдоль окружности</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def label(x, y, s, size=17, col=INK, bold=False, align="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{col}" font-weight="{700 if bold else 400}" text-anchor="{align}">{s}</text>'
        )

    def path(points, color, width=1, fill="none"):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(
            f'<polyline points="{coords}" fill="{fill}" stroke-width="{width}" stroke="{color}"/>'
        )

    def line(x, y, u, v, col=GRID, w=1):
        path([(x, y), (u, v)], col, w)

    def dot(x, y, color):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5.5" fill="{color}" stroke="white" stroke-width="2"/>'
        )

    label(44, 41, "PHYSICS CAS     /     051     •     ПОИСК ДЕЙСТВИЯ", 16, SEA, True)
    label(44, 84, "Одинаковая геометрия, разные скорости волн", 35, INK, True)
    label(
        44,
        120,
        "Заряженная чёрная дыра из работы 050     /     Фон A     /     Пространственная окружность",
        19,
        MUTE,
    )
    label(80, 174, "Где энергия возмущений положительна", 21, INK, True)
    label(663, 174, "Скорость вдоль окружности, v/c", 21, INK, True)
    p = data["parameters"]
    low, high = map(value, data["interval"]["t_bounds"])

    def X(k):
        return 80 + 438 * k / 0.26

    def Y(a):
        return 508 - 290 * (a - 1.35) / 0.08

    for i in range(6):
        k = i * 0.05
        line(X(k), 218, X(k), 508)
        label(X(k), 532, f"{k:g}", 15, MUTE, align="middle")
    for i in range(5):
        a = 1.35 + 0.02 * i
        line(80, Y(a), 518, Y(a))
        label(67, Y(a) + 5, f"{a:g}", 15, MUTE, align="end")
    label(58, 204, "a", 18, INK, True)
    label(535, 531, "k", 18, INK, True)
    cap = sqrt((6 + low - 2 * high) / 3)
    ks = [cap * i / 150 for i in range(151)]
    area = [(X(k), Y(sqrt(high - 2 + 2 * k * k))) for k in ks]
    area += [(X(k), Y(sqrt(1 + (low + k * k) / 2))) for k in ks[::-1]]
    path(area, SEA, 1, "#a7dbce")
    dot(X(value(p["k"])), Y(value(p["a"])), INK)
    line(X(0.2) - 5, Y(1.4) + 5, 360, 465, INK)
    label(349, 470, "k = 1/5,  a = 7/5", 17, INK, True, "end")
    label(80, 572, "На сетке прошла 1 из 361 пары", 18, SEA, True)

    c, h = [sum(map(value, row)) / 2 for row in data["interval"]["horizons"]]

    def XX(x):
        return 664 + 456 * (x - c) / (h - c)

    def YY(v):
        return 508 - 290 * log2(v) / 6

    for v in (1, 2, 4, 8, 16, 32, 64):
        line(664, YY(v), 1120, YY(v), GRID if v != 1 else INK, 1 if v != 1 else 2)
        label(652, YY(v) + 5, str(v), 15, MUTE, align="end")
    for pos in (c, 0.59, 0.62, 0.65, h):
        line(XX(pos), 218, XX(pos), 508)
        label(XX(pos), 532, f"{pos:.3f}", 15, MUTE, align="middle")
    label(1150, 532, "M/r", 16, INK, True)
    q, lam = map(value, (data["patch"]["q"], data["patch"]["lambda"]))
    A = value(p["A"])
    for i, law in enumerate(data["actions"]):
        color = [SEA, RED][i]
        curve = []
        for j in range(301):
            pos = c + j * (h - c) / 300
            t = 6 * lam / (q * pos**4)
            curve.append((XX(pos), YY(sqrt(t / ((A - t) * value(law["rho"]))))))
        path(curve, color, 3)
        dot(
            XX(value(data["interval"]["point"])), YY(sqrt(value(law["fibre_speed_squared"]))), color
        )
        x = 664 + i * 151
        line(x, 565, x + 28, 565, color, 4)
        label(x + 38, 571, "ρ = " + law["rho"], 17, color, True)
    label(1120, 571, "шкала log₂", 16, MUTE, align="end")
    line(44, 596, 1156, 596)
    speeds = [
        f"{sqrt(value(row['fibre_speed_squared'])):.2f}".replace(".", ",")
        for row in data["actions"]
    ]
    label(
        44,
        631,
        f"Обе модели точно воспроизводят фон. В точке M/r = 0,6 скорость выбранной моды равна {speeds[0]} c и {speeds[1]} c.",
        18,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    data = json.loads((root / "dynamics.json").read_text())["circle"]
    write_file(root / "cones.svg", draw(data))
