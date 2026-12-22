"""Study 040. Actual first-channel predictions on an unseen spatial mode."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(out):
    navy, teal, rust, gray, grid = "#132e44", "#007466", "#ac4822", "#476476", "#cfdbdf"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Прогноз амплитуды на новой пространственной моде</title>',
        '<desc id="desc">Модель одной сетки расходится с измерением на первом шаге. Модель с поправкой на шаг сетки проходит проверку на всех восьми шагах.</desc>',
        '<rect width="1200" height="790" fill="#f7fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def label(x, y, s, size=19, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}" fill="{color}">{s}</text>'
        )

    def line(x1, y1, x2, y2, color=grid, width=1):
        svg.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{color}" stroke-width="{width}"/>')

    def dot(x, y):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="5" fill="white" stroke="{navy}" stroke-width="3"/>'
        )

    def num(v):
        return f"{float(Q(v)):.7f}".replace(".", ",")

    def X(k):
        return 106 + 127 * k

    def Y(x):
        return round(361 - 162 * float(Q(x)), 2)

    first, second = [json.loads((out / (s + ".json")).read_text()) for s in ("coarse", "corrected")]
    assert first["input"]["observed"] == second["input"]["observed"]
    data = first["input"]["observed"]["mode"]
    label(
        54,
        46,
        "PHYSICS CAS     /     040                                      СИНТЕТИЧЕСКИЙ ОПЫТ",
        17,
        teal,
        700,
    )
    label(52, 100, "Как смена сетки выявляет ложный член уравнения", 39, navy, 700)
    label(
        54,
        139,
        "Поле h в узле 0   ·   Пятиточечная схема   ·   Проверка на моде q = 8 при шаге сетки 1/2",
        22,
        gray,
    )
    for tick in (1, 0.5, 0, -0.5, -1):
        y = Y(tick)
        line(100, y, 1132, y, gray if tick == 0 else grid)
        label(82, y + 6, str(tick).replace(".", ","), 18, gray, anchor="end")
    for k in range(9):
        label(X(k), 565, str(k), 18, gray, anchor="middle")
    label(1091, 603, "Шаг времени", 17, gray, anchor="end")
    for exp, color, dash in ((first, rust, ' stroke-dasharray="11 7"'), (second, teal, "")):
        table = exp["forecasts"]["mode"]
        coords = [(X(i), Y(v)) for i, v in enumerate(["1", *[row[0] for row in table["witness"]]])]
        points = " ".join(f"{x},{y}" for x, y in coords)
        svg.append(
            f'<polyline fill="none" stroke="{color}" stroke-width="4" points="{points}"{dash}/>'
        )
    for i, row in enumerate(data, 1):
        dot(X(i), Y(row[0]))
    line(101, 597, 118, 597, rust, 4)
    line(125, 597, 142, 597, rust, 4)
    label(155, 603, "Одна сетка", 19, rust, 700)
    line(319, 597, 360, 597, teal, 4)
    label(372, 603, "С учётом шага сетки", 19, teal, 700)
    dot(642, 597)
    label(660, 603, "Измерения", 19, navy, 700)
    line(54, 633, 1146, 633)
    label(54, 672, "Первый шаг", 22, navy, 700)
    label(54, 711, "Прогноз для всего семейства", 17, gray)
    label(54, 739, "Границы округлены", 17, gray)
    for x, color, exp, name in (
        (367, rust, first, "Одна сетка"),
        (755, teal, second, "С учётом шага сетки"),
    ):
        l, h = exp["forecasts"]["mode"]["bands"][0][0]
        label(x, 672, name, 21, color, 700)
        label(x, 710, num(l) + " … " + num(h), 24, color)
    label(
        367,
        751,
        "Показание    " + num(data[0][0]) + "   ±   " + num(first["input"]["error"]),
        21,
        navy,
        700,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    path = Path(sys.argv[1])
    write_file(path / "comparison.svg", chart(path))
