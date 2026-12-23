"""Draw modal speeds and the continuous angular scan from exact reports."""

import json
import sys
from fractions import Fraction
from math import asin, cos, pi, sin, sqrt
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(mixed, hidden):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Скорости шести поляризаций и пример нарушения между осями</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def text(x, y, s, size=18, col=INK, bold=False, align="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{col}" font-weight="{700 if bold else 400}" text-anchor="{align}">{s}</text>'
        )

    def path(points, color, width=1):
        data = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(
            f'<polyline points="{data}" fill="none" stroke-width="{width}" stroke="{color}"/>'
        )

    def dot(x, y, col, size=6):
        svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{size}" fill="{col}"/>')

    def number(v, places=3):
        return f"{v:.{places}f}".replace(".", ",")

    text(45, 52, "Волны в двух моделях", 32, INK, True)
    text(
        45,
        88,
        "Скорости в долях скорости света. Красным выделен выход за световой конус метрики.",
        21,
        MUTE,
    )
    path([(45, 116), (1155, 116)], GRID, 2)
    path([(620, 144), (620, 594)], GRID, 2)
    text(45, 163, "Два поля на одной геометрии", 23, INK, True)
    text(45, 196, "Шесть скоростей в каждом направлении", 18, MUTE)
    text(45, 225, "Номер по возрастанию", 15, MUTE)
    for col, (key, label, limit) in enumerate(
        (("angular", "По касательной", 1.2), ("fibre", "Вдоль окружности", 8))
    ):
        x0 = 100 + 263 * col
        w = 150
        text(x0 + 87, 262, label, 18, INK, True, "middle")
        speeds = []
        for a, b, m in mixed["modes"][key]["real"]:
            val = float((Fraction(a) + Fraction(b)) / 2)
            if val > 0:
                speeds.extend([val] * m)
        for i, val in enumerate(speeds):
            y = 301 + 44 * i
            x = x0 + w * val / limit
            color = SEA if val <= 1 else RED
            if not col:
                text(50, y + 6, i + 1, 18, MUTE)
            path([(x0, y), (x0 + w, y)], GRID, 3)
            path([(x0, y), (x, y)], color, 4)
            dot(x, y, color)
            text(x0 + w + 14, y + 6, number(val, 4), 17, color, True)
        xc = x0 + w / limit
        path([(xc, 281), (xc, 544)], INK, 1.5)
        text(xc, 565, "c", 18, INK, True, "middle")
        text(x0 + 85, 596, "Шкала от 0 до " + number(limit, 1), 16, MUTE, False, "middle")
    text(660, 163, "Проверки осей недостаточно", 23, INK, True)
    text(660, 196, "Быстрая мода в плоскости 1–2", 18, MUTE)

    # For the displayed rank-one magnetic update the fast squared speed
    # equals 41/50 + 2/25 (3 - (n1-n2+n3)^2).
    def Y(speed):
        return 540 - 300 * (speed - 0.94) / 0.10

    def X(angle):
        return 729 + 410 * angle / 180

    for s in (0.94, 0.96, 0.98, 1, 1.02, 1.04):
        y = Y(s)
        path([(X(0), y), (X(180), y)], INK if s == 1 else GRID, 1.5)
        text(715, y + 6, number(s, 2), 16, MUTE, False, "end")
    for deg in (0, 45, 90, 135, 180):
        x = X(deg)
        path([(x, 240), (x, 540)], GRID)
        text(x, 568, f"{deg}°", 17, MUTE, False, "middle")

    def speed(angle):
        rad = pi * angle / 180
        return sqrt(41 / 50 + 2 / 25 * (3 - (cos(rad) - sin(rad)) ** 2))

    cross = asin(0.25) * 90 / pi
    for a, b, col in ((0, cross, SEA), (cross, 90 - cross, RED), (90 - cross, 180, SEA)):
        angles = (a + (b - a) * k / 200 for k in range(201))
        path([(X(theta), Y(speed(theta))) for theta in angles], col, 4)
    for deg in (0, 90, 180):
        dot(X(deg), Y(speed(deg)), SEA)
    x, y = X(45), Y(speed(45))
    dot(x, y, RED)
    text(x, y - 13, number(speed(45), 4), 17, RED, True, "middle")
    text(935, 596, "Угол к первой оси", 16, MUTE, False, "middle")
    text(45, 635, "052    /    Заряженный фон при M/r = 3/5", 16, MUTE, True)
    text(660, 635, "Независимый пример с одним полем", 16, MUTE, True)
    n = list(map(Fraction, hidden["cone"]["witness"]["normal"]))
    fastest = Fraction(41, 50) + Fraction(2, 25) * (3 - (n[0] - n[1] + n[2]) ** 2)
    a, b, _ = hidden["modes"]["witness"]["real"][-1]
    if not Fraction(a) ** 2 <= fastest <= Fraction(b) ** 2:
        raise ValueError("The angular curve does not match the isolated speed")
    return "\n".join(svg + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    write_file(
        root / "speeds.svg",
        draw(*(json.loads((root / f"{k}.json").read_text()) for k in ("mixed", "hidden"))),
    )
