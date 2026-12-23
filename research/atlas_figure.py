"""Plot the isolated top roots and the two ambiguity witnesses in study 053."""

import json
import sys
from pathlib import Path

import sympy as sp

from physics_cas.atlas import recover
from physics_cas.atlas_completion import bound
from physics_cas.atlas_optics import derivatives
from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def curve(report):
    xs, h, _ = recover(report["input"])
    jets = derivatives(xs, h)
    points = []
    for i in range(101):
        t = sp.Rational(i, 100)
        x = sp.Matrix([1, t, 0, 0])
        at = dict(zip(xs, x, strict=True))
        p, G = (obj.xreplace(at) for obj in jets)
        a, b = map(sp.Rational, bound(x, p, G).polynomial()["largest"])
        points.append((float(t), float((a + b) / 2)))
    return points


def draw(report):
    data = curve(report)
    area = report["paths"]["ratio"]
    boundary = float(sp.Rational(area["points"][1]["at"][0]))
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Наименьшая возможная граница скорости для двух полей</title>",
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

    def dot(x, y, col):
        svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" fill="{col}"/>')

    def num(x, n=2):
        return f"{x:.{n}f}".replace(".", ",")

    text(50, 54, "Какая скорость неизбежна при заданной геометрии?", 31, INK, True)
    text(
        50,
        93,
        "Два поля. По вертикали показан минимум квадрата скорости самой быстрой угловой волны.",
        20,
        MUTE,
    )
    path([(50, 122), (1150, 122)], GRID, 2)

    def X(t):
        return 118 + 625 * t

    def Y(v):
        return 543 - 360 * (v - 0.88) / 0.18

    for i in range(6):
        t = i / 5
        path([(X(t), Y(0.88)), (X(t), Y(1.06))])
        text(X(t), 575, num(t, 1), 17, MUTE, False, "middle")
    for i in range(10):
        v = 0.88 + 0.02 * i
        path([(X(0), Y(v)), (X(1), Y(v))], INK if i == 6 else GRID, 2 if i == 6 else 1)
        text(100, Y(v) + 6, num(v), 17, MUTE, False, "end")
    text(50, 159, "v² / c²", 18, INK, True)
    path([(X(boundary), Y(0.88)), (X(boundary), Y(1.06))], MUTE, 1.5)
    text(X(boundary), 166, "0,51586…", 18, INK, True, "middle")
    end = (X(boundary), Y(1))
    path([(X(t), Y(v)) for t, v in data if t < boundary] + [end], RED, 4)
    path([end] + [(X(t), Y(v)) for t, v in data if t > boundary], SEA, 4)
    for t, v in (data[0], data[-1], (boundary, 1)):
        dot(X(t), Y(v), RED if v > 1 else SEA)
    text(135, Y(data[0][1]) - 10, "21/20", 18, RED, True)
    text(730, Y(data[-1][1]) + 30, "361/400", 18, SEA, True, "end")
    text(431, 620, "Второе электрическое смещение при первом, равном 1", 18, INK, False, "middle")
    text(804, 187, "Одна модель на все заряды", 22, INK, True)
    for y, title, lines, color in (
        (
            240,
            "До границы",
            ["При любом выборе действия", "хотя бы одна мода быстрее", "света в данной метрике."],
            RED,
        ),
        (
            409,
            "Начиная с границы",
            [
                "Существует локальный отклик,",
                "при котором все скорости",
                "укладываются в предел c.",
            ],
            SEA,
        ),
    ):
        text(804, y, title, 21, color, True)
        for i, line in enumerate(lines):
            text(804, y + 38 + 27 * i, line, 19)
    text(804, 566, "Нулевые магнитные потоки.", 17, MUTE)
    text(804, 593, "Закон восстановлен по трём", 17, MUTE)
    text(804, 620, "синтетическим профилям.", 17, MUTE)
    return "\n".join(svg + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    out = Path(sys.argv[1])
    write_file(out / "bound.svg", draw(json.loads((out / "optics.json").read_text())))
