"""Plot the full set of replies and the minimax design curves for study 054."""

import json
import sys
from fractions import Fraction
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(runs):
    data = runs["electric"]
    a, b = (Fraction(p["projection"]) for p in data["extremes"])
    mean, rad = (a + b) / 2, (b - a) / 2
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Диск допустимых ответов и ошибка восстановления при ограниченном числе проб</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def text(x, y, s, size=18, col=INK, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" fill="{col}" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}">{s}</text>'
        )

    def path(points, color=GRID, w=1):
        nodes = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(f'<polyline points="{nodes}" stroke="{color}" stroke-width="{w}" fill="none"/>')

    def circle(x, y, r, fill, stroke, w=2):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" stroke="{stroke}" stroke-width="{w}"/>'
        )

    text(50, 52, "Какие измерения различают модели?", 33, INK, True)
    path([(50, 78), (1150, 78)])
    path([(590, 108), (590, 614)])
    text(50, 127, "Два поля  /  Один векторный ответ", 24, INK, True)
    text(50, 161, "Поперечная электрическая проба по второму полю", 18, MUTE)
    circle(296, 365, 146, "#e3f2ec", SEA, 4)
    path([(105, 365), (486, 365)], MUTE)
    path([(296, 203), (296, 529)], MUTE)
    text(307, 206, "δH₂", 19)
    text(495, 371, "δD₂", 19)
    for x, y, val in [(150, 365, a), (442, 365, b)]:
        circle(x, y, 8, RED, PAPER)
        text(x + (-34 if x < 296 else 34), 398, str(val), 19, INK, True, "middle")
    circle(296, 365, 4, INK, INK)
    text(309, 352, str(mean), 17, MUTE)
    text(310, 247, str(rad), 17, MUTE)
    text(50, 576, "На всей окружности скорости волн одинаковы.", 19, SEA, True)
    text(50, 609, "Точки по краям дают разные ответы на одну пробу.", 18, MUTE)
    text(632, 127, "Четыре поля  /  План эксперимента", 24, INK, True)
    text(632, 161, "Наибольшая ошибка в операторной норме", 18, MUTE)

    def ycoord(v):
        return 484 - 480 * float(v)

    for i in range(4):
        y = ycoord(i / 5)
        text(663, y + 6, ("0" if not i else f"0,{i * 2}"), 16, MUTE, False, "end")
        path([(679, y), (1140, y)])
    for i, x in enumerate(range(704, 1125, 140)):
        text(x, 511, i, 17, MUTE, False, "middle")
    text(908, 541, "Число проб", 17, MUTE, False, "middle")
    for j, (key, color, label) in enumerate(
        (("restricted", RED, "Доступный набор"), ("four", SEA, "Свободный выбор"))
    ):
        series = [Fraction(row["error"][0]) for row in runs[key]["plan"]["menu"]]
        offset = 21 if j == 0 else -21
        for i, val in enumerate(series):
            x = 704 + 140 * i + offset
            h = 484 - ycoord(val)
            if h:
                svg.append(
                    f'<rect x="{x - 18}" y="{484 - h:.2f}" width="36" height="{h:.2f}" rx="2" fill="{color}"/>'
                )
            else:
                circle(x, 484, 4, color, color)
        text((1045, 923)[j], 365, str(series[2]), 18, color, True, "middle")
        path([((1045, 923)[j], 376), (984 + offset, ycoord(series[2]) - 6)], color, 1.5)
        x = 650 + j * 256
        circle(x, 594, 6, color, color)
        text(x + 17, 600, label, 18, INK)
    svg.append("</g></svg>\n")
    return "\n".join(svg)


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    flow = json.loads((folder / "polar.json").read_text())
    write_file(folder / "design.svg", draw(flow["results"]))
