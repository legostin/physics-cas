"""Render the determinant hulls and their one-dimensional projections in kHz."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file

from .campaign_corners import extent
from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(data):
    polygons = {
        k: [(Q(x) / 1000, Q(y) / 1000) for x, y in hull] for k, hull in data["hulls"].items()
    }
    colors = {"S39": SEA, "TW": RED}
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 650" width="1200" height="650">',
        "<title>Прогнозы изотопных сдвигов иттербия при допуске 1,2 для 436 нм</title>",
        f'<rect width="1200" height="650" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def label(x, y, text, size=17, c=INK, bold=False, anchor="start"):
        svg.append(
            f'<text fill="{c}" font-size="{size}" font-weight="{700 if bold else 400}" x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}">{text}</text>'
        )

    def line(a, b, x, y, c=GRID, n=1):
        svg.append(f'<path d="M{a:.1f},{b:.1f} L{x:.1f},{y:.1f}" stroke="{c}" stroke-width="{n}"/>')

    def number(v):
        return f"{float(v):.3f}".replace("-", "−").replace(".", ",")

    label(42, 47, "Два расчёта отклика иттербия", 30, INK, True)
    label(
        42,
        80,
        "Отклонения от опубликованных сдвигов в кГц. Для 436 нм использованы пять интервалов с множителем 1,2.",
        18,
        MUTE,
    )
    for k, x in (("S39", 926), ("TW", 1060)):
        line(x, 39, x + 32, 39, colors[k], 9)
        label(x + 42, 46, k, 19, colors[k], True)
    label(42, 130, "Совместные прогнозы", 21, INK, True)
    label(644, 130, "Диапазоны по отдельным линиям", 21, INK, True)

    def px(v):
        return 562 + 21 * float(v)

    def py(v):
        return 169 - 22 * float(v)

    for x in (-20, -15, -10, -5, 0):
        line(px(x), 169, px(x), 565)
        label(px(x), 590, str(x).replace("-", "−"), 16, MUTE, anchor="middle")
    for y in (-16, -12, -8, -4, 0):
        line(79, py(y), 562, py(y))
        label(68, py(y) + 6, str(y).replace("-", "−"), 16, MUTE, anchor="end")
    label(79, 157, "Δ431", 16, MUTE)
    label(570, 590, "Δ467", 16, MUTE)
    for k, poly in polygons.items():
        path = " ".join(f"{px(y):.2f},{py(x):.2f}" for x, y in poly)
        svg.append(
            f'<polygon points="{path}" fill="{colors[k]}" fill-opacity=".24" stroke="{colors[k]}" stroke-width="1.6"/>'
        )
    svg.append(f'<circle cx="562" cy="169" r="5" fill="{INK}"/>')
    label(548, 161, "данные", 15, INK, False, "end")
    line(607, 127, 607, 570)
    for title, n, low, y in (
        ("431 нм", (1, 0), -18, 174),
        ("467 нм", (0, 1), -22, 265),
        ("Δ431 − 6/11 × Δ467", (1, Q(-6, 11)), -6, 419),
    ):
        if y == 419:
            label(644, 374, "Найденная комбинация", 21, INK, True)
        label(644, y, title, 18, INK, True)
        left, right = 648, 1140
        for k, dy in (("S39", 21), ("TW", 45)):
            a, b = extent(polygons[k], n)
            x = left + (1 - float(a) / low) * (right - left)
            z = left + (1 - float(b) / low) * (right - left)
            line(left, y + dy, right, y + dy, GRID, 2)
            line(x, y + dy, z, y + dy, colors[k], 11)
            if y == 419:
                label(
                    644,
                    515 if k == "S39" else 544,
                    f"{k}     от {number(a)} до {number(b)}",
                    18,
                    colors[k],
                    True,
                )
        label(right + 8, y + 39, "0", 14, MUTE)
    label(644, 582, "Зазор ≈ 214 Гц. Ошибка комбинации до 15,27 Гц.", 18, INK, True)
    label(
        42,
        627,
        "Области и полосы показывают выпуклые оболочки до ошибок будущих измерений. Опубликованная точка вне обеих.",
        16,
        MUTE,
    )
    return "\n".join(svg + ["</g></svg>", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(
        folder / "contrast.svg", draw(json.loads((folder / "controls.json").read_text())["polygon"])
    )
