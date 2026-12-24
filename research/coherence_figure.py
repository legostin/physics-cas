"""Diagnostic plot of the material menu, displaying only already certified numbers."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(data):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1180 610">',
        "<title>Как выбор пар материалов меняет худшую ошибку прогноза по часам</title>",
        f'<rect width="1180" height="610" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def label(x, y, t, size=18, c=INK, b=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{c}" font-weight="{700 if b else 400}" text-anchor="{anchor}">{t}</text>'
        )

    def line(x, y, a, b, c=GRID, w=1):
        svg.append(f'<path d="M{x:.2f},{y} L{a:.2f},{b}" stroke="{c}" stroke-width="{w}"/>')

    label(40, 49, "Часы и свободное падение в поле Солнца", 30, INK, True)
    label(
        40,
        84,
        "Гарантированная ошибка для 10¹² kα при полуширине каждой новой пробы 210 × 10⁻¹⁵ по η.",
        19,
        MUTE,
    )
    label(40, 137, "Дополнительные пары", 18, INK, True)
    label(1136, 137, "Меньше — точнее", 17, MUTE, False, "end")

    def px(v):
        return 350 + float(v) * 0.192

    for x in range(0, 3501, 500):
        label(px(x), 169, str(x), 15, MUTE, False, "middle")
        line(px(x), 182, px(x), 515)
    for count, start, color in ((1, 209, RED), (2, 391, SEA)):
        selected = [v for v in data["finite_designs"] if len(v["add"]) == count][:3]
        for j, item in enumerate(selected):
            y = start + j * 47
            names = "  +  ".join(k.replace("_", "–") for k in item["add"])
            v = Q(item["radius"])
            label(40, y + 7, names, 19, INK, j == 0)
            line(px(0), y, px(v), y, color, 15)
            label(px(v) + 13, y + 6, f"{float(v):.2f}".replace(".", ","), 18, color, True)
    line(40, 348, 1136, 348)
    label(
        40,
        552,
        "Показаны три лучших плана для одной и для двух новых проб. Всего проверено 46 планов.",
        17,
        MUTE,
    )
    label(
        40,
        582,
        "Предполагаются три коэффициента отклика и произвольные амплитуды источников. Точность проб задана условно.",
        17,
        MUTE,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    write_file(root / "plans.svg", draw(json.loads((root / "controls.json").read_text())))
