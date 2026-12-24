"""Helicity contributions relative to the mean total, for plotting only."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA
from .intensity_checks import tensor


def draw(data):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Две модели при трёх массах. Как исчезает и появляется разница</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def label(x, y, s, size=18, col=INK, bold=False, align="start"):
        svg.append(
            f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" font-weight="{700 if bold else 400}" text-anchor="{align}">{s}</text>'
        )

    def line(points, color=GRID, w=1):
        pts = " ".join(f"{x:.1f},{y:.1f}" for x, y in points)
        svg.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="{w}"/>')

    label(45, 42, "PHYSICS CAS    /    059    •    РАССЕЯНИЕ", 16, SEA, True)
    label(44, 88, "Почему две разные модели дают одинаковый сигнал", 34, INK, True)
    label(
        45,
        125,
        "Разность показаний моделей A и B в процентах от средней полной интенсивности при s = 1",
        20,
        MUTE,
    )
    line([(45, 151), (1155, 151)])
    label(45, 193, "Вклад каждой поляризации", 24, INK, True)
    label(45, 223, "m² = 1     •     Два вклада точно компенсируются", 17, MUTE)
    label(646, 193, "Суммарный сигнал", 24, INK, True)
    label(646, 223, "При m² = 3 компенсация нарушается", 17, MUTE)

    def pos(panel, x, y):
        return (697 if panel else 95) + 445 * (x - 0.1) / 0.28, (
            275 - y * 21 if panel else 401 - y * 74
        )

    for panel, ticks in enumerate(([-2, -1, 0, 1, 2], [-12, -9, -6, -3, 0])):
        for y in ticks:
            a, b = pos(panel, 0.1, y), pos(panel, 0.38, y)
            line([a, b])
            label(a[0] - 12, a[1] + 6, str(y), 16, MUTE, False, "end")
        for j in range(5):
            x = 0.10 + 0.07 * j
            a = pos(panel, x, 0)
            line([(a[0], 253), (a[0], 551)])
            label(a[0], 579, f"{x:.2f}".replace(".", ","), 16, MUTE, False, "middle")
        label(pos(panel, 0.24, 0)[0], 617, "Передача импульса  −t", 18, MUTE, False, "middle")

    def diff(m, x):
        t, z = -x, x - 1
        vals = [
            [tensor(f, k, t, z, 2, data["branches"][branch]) ** 2 for branch in ("left", "right")]
            for f, k in ((0, 2 * z - m * t), (2 * t, -m * t))
        ]
        return [float(200 * (a - b) / sum(map(sum, vals))) for a, b in vals]

    xs = [Q(i, 500) for i in range(50, 191)]
    for j, color in enumerate((RED, SEA)):
        line([pos(0, float(x), diff(1, x)[j]) for x in xs], color, 3.5)
    line([pos(0, 0.1, 0), pos(0, 0.38, 0)], INK, 2.5)
    line([pos(1, float(x), sum(diff(3, x))) for x in xs], RED, 3.5)
    line([pos(1, 0.1, 0), pos(1, 0.38, 0)], SEA, 3.5)
    label(365, 288, "σ = +1", 18, SEA, True)
    label(365, 518, "σ = −1", 18, RED, True)
    label(120, 385, "Сумма", 17, INK, True)
    label(991, 263, "m² = 1 и 2", 18, SEA, True)
    label(865, 497, "m² = 3", 18, RED, True)
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    path = Path(sys.argv[1])
    write_file(path / "helicity.svg", draw(json.loads((path / "two.json").read_text())))
