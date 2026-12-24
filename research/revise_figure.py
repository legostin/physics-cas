"""Compare withheld measurements with the distinct TW transfer intervals."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(data):
    center, e = map(Q, data["input"]["reading"])
    model = data["results"]["TW"]
    families = model["sparse"]["families"]
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 750">',
        "<title>Перенос 171 четырёхчленной формулы на шестой переход иттербия</title>",
        f'<rect width="1200" height="750" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def text(x, y, s, size=17, color=INK, bold=False, anchor="start"):
        svg.append(
            f'<text fill="{color}" font-size="{size}" font-weight="{700 if bold else 400}" x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, x2, y2, color=GRID, width=1):
        svg.append(
            f'<path d="M{x:.2f},{y:.2f} L{x2:.2f},{y2:.2f}" stroke="{color}" stroke-width="{width}"/>'
        )

    def px(v):
        return 955 + 53 * float(v)

    text(42, 47, "Иттербий   /   361 нм   /   ¹⁶⁸Yb − ¹⁷⁰Yb", 30, INK, True)
    text(
        42,
        83,
        "Отклонение от опубликованного центра в кГц. Полоса показывает интервал измерения ±0,710 кГц.",
        19,
        MUTE,
    )
    text(42, 132, "Пример слагаемых", 17, INK, True)
    text(333, 132, "Наборов", 17, INK, True, "end")
    svg.append(
        f'<rect x="{px(-e / 1000):.2f}" y="148" width="{px(2 * e / 1000) - px(0):.2f}" height="480" fill="#dce8f6"/>'
    )
    for tick in range(-10, 5, 2):
        x = px(tick)
        text(x, 132, str(tick).replace("-", "−"), 17, MUTE, False, "middle")
        line(x, 148, x, 628, MUTE if tick == 0 else GRID)
    for j, f in enumerate(families):
        y = 168 + 37 * j
        name = ",  ".join(f["equations"][0]).replace("^2", "²").replace("*", "·")
        text(42, y + 6, name, 18)
        text(333, y + 6, len(f["equations"]), 17, MUTE, False, "end")
        line(366, y, 1167, y, GRID)
        for key, color, width in [("prediction", RED, 6), ("uniform", SEA, 11)]:
            for a, b in f[key]:
                line(px((Q(a) - center) / 1000), y, px((Q(b) - center) / 1000), y, color, width)
        if j in model["retained"]:
            svg.append(f'<circle cx="354" cy="{y}" r="5" fill="{INK}"/>')
    line(42, 665, 78, 665, RED, 6)
    text(89, 671, "Экстраполяция")
    line(311, 665, 347, 665, SEA, 11)
    text(359, 671, "С прежним допуском")
    svg.append(f'<circle cx="636" cy="665" r="5" fill="{INK}"/>')
    text(650, 671, "Есть пересечение с интервалом измерения")
    text(
        42,
        718,
        "В рамках прежнего допуска ближайшая граница прогноза проходит на 40,83 Гц ниже измеренного интервала.",
        18,
        INK,
        True,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    write_file(root / "transfer.svg", draw(json.loads((root / "tested.json").read_text())))
