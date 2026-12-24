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
        "<title>Зависимость лучшего плана от априорного ограничения кваркового отклика</title>",
        f'<rect width="1180" height="610" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def label(x, y, t, size=18, c=INK, b=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{c}" font-weight="{700 if b else 400}" text-anchor="{anchor}">{t}</text>'
        )

    def line(x, y, a, b, c=GRID, w=1):
        svg.append(f'<path d="M{x:.2f},{y} L{a:.2f},{b}" stroke="{c}" stroke-width="{w}"/>')

    from math import log10

    label(40, 52, "Как меняется выбор материалов для двух проб", 31, INK, True)
    label(
        40,
        89,
        "Общая ошибка ядерного коэффициента до 10 %. Каждый план выбран среди 46 вариантов.",
        20,
        MUTE,
    )
    label(40, 150, "Предел |p_q|", 18, INK, True)
    label(203, 150, "Пары материалов", 18, INK, True)
    label(528, 150, "Гарантированная ошибка отклика часов", 18, INK, True)
    label(1136, 150, "Меньше — точнее", 17, MUTE, False, "end")

    def px(v):
        return 538 + 136 * (log10(float(v)) - 2)

    def number(v):
        return f"{round(v):,}".replace(",", " ")

    for i in range(2, 7):
        x = px(10**i)
        label(x, 191, number(10**i), 16, MUTE, False, "middle")
        line(x, 202, x, 455)
    colors = {}
    for i, (k, item) in enumerate(sorted(data["caps"].items(), key=lambda p: int(p[0]))):
        y = 230 + 49 * i
        names = "  +  ".join(k.replace("_", "–") for k in item["add"])
        if names not in colors:
            colors[names] = [SEA, INK, RED][len(colors)]
        color = colors[names]
        label(40, y + 6, number(int(k)), 19)
        label(203, y + 6, names, 19, color, True)
        x = px(Q(item["worst"]))
        line(px(100), y, x, y, color, 5)
        svg.append(f'<circle cx="{x:.2f}" cy="{y}" r="7" fill="{color}"/>')
        label(x + 14, y + 6, number(Q(item["worst"])), 18, color, True)
    line(40, 474, 1137, 474)
    label(
        40,
        511,
        "Без ограничения на кварковый отклик ни один план не гарантирует конечной ошибки.",
        21,
        RED,
        True,
    )
    label(
        40,
        552,
        "По горизонтали — логарифмическая шкала для ошибки в единицах 10¹² kα. Показаны округлённые результаты.",
        17,
        MUTE,
    )
    label(
        40,
        581,
        "Все пять ограничений — сценарии чувствительности. Достижимость точности новых измерений не проверялась.",
        17,
        MUTE,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    write_file(root / "plans.svg", draw(json.loads((root / "controls.json").read_text())))
