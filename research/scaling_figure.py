"""Recreate the SPARC figure from the exact report. Floats are only for drawing."""

import json
from fractions import Fraction as Q
from math import log10
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1] / "reports/scaling"


def figure():
    r = json.loads((ROOT / "galaxies.json").read_text())
    raw = r["sample"]
    coefs = r["all"]["ranges"]
    teal, red, blue, ink, muted, grid = (
        "#007260",
        "#b04a22",
        "#2955ae",
        "#172c45",
        "#495f75",
        "#d6e2ea",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img">',
        "<title>Галактики SPARC, сравнение степенных моделей</title>",
        "<desc>Слева средние значения ускорений и две почти совпадающие на наблюдаемом участке кривые. Справа число совместимых точек до и после требования общего коэффициента.</desc>",
        '<rect width="1200" height="615" fill="#f0f5f8"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, value, size=17, color=ink, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{escape(str(value))}</text>'
        )

    def line(x, y, u, v, color, w=1):
        svg.append(
            f'<line x1="{x}" x2="{u}" y1="{y}" y2="{v}" stroke="{color}" stroke-width="{w}"/>'
        )

    def dot(x, y, c):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5.4" fill="{c}" stroke="white" stroke-width="1.4"/>'
        )

    def legend(x, y, color, name):
        line(x, y - 6, x + 21, y - 6, color, 3)
        text(x + 29, y, name, 16, muted)

    text(31, 46, "Как выбор данных меняет результат", 31, ink, 700)
    text(32, 79, "SPARC   /   14 средних значений и 2 693 отдельных наблюдения", 19, muted)
    for a in (24, 610):
        svg.append(f'<rect x="{a}" y="105" width="565" height="456" rx="16" fill="white"/>')
    text(50, 148, "Два предельных показателя", 23, ink, 700)
    legend(50, 183, teal, "3/5, модель 150")
    legend(235, 183, red, "1/2, модель 16")
    dot(439, 177, ink)
    text(452, 183, "Средние", 16, muted)
    text(50, 222, "lg g наблюдаемого", 16, muted)

    def px(x):
        return 101 + (x + 13) * 101

    def py(y):
        return 483 - (y + 11.8) * 86

    for j in range(-13, -8):
        x = px(j)
        line(x, 237, x, 483, grid)
        text(x, 506, j, 15, muted, 400, "middle")
    for j in (-11, -10, -9):
        y = py(j)
        line(101, y, 546, y, grid)
        text(88, y + 5, j, 15, muted, 400, "end")
    text(540, 539, "lg g барионного, оба ускорения в м/с²", 16, muted, 400, "end")
    half = r["asymptotes"]["1/2,1"]["threshold"]
    for i, c, band in [(half["id"], red, half["range"]), (150, teal, coefs["150"])]:
        formula = r["laws"][i]
        k, n = formula["k"], formula["n"]
        (a,) = formula["powers"]
        value = float(sum(map(Q, band)) / 2)
        points = []
        for j in range(221):
            t = -13 + j / 50
            x = 10 ** (t + 10)
            l, h = x, 1000
            for _ in range(60):
                y = (l + h) / 2
                if y**k * (1 - (x / y) ** n) > value * x**a:
                    h = y
                else:
                    l = y
            points.append(f"{px(t):.2f},{py(log10(h) - 10):.2f}")
        svg.append(
            f'<polyline fill="none" stroke="{c}" stroke-width="3" points="{" ".join(points)}"/>'
        )

    def center(v):
        if not isinstance(v, list):
            return log10(float(Q(v))) - 10
        return log10(float(Q(v[0]) * Q(v[1]))) / 2 - 10

    for _, x, y in r["input"]["train"] + r["input"]["pool"]:
        dot(px(center(x)), py(center(y)), ink)

    text(636, 148, "Сколько точек допускает модель", 23, ink, 700)
    dot(642, 177, blue)
    text(655, 183, "Свободный C", 16, muted)
    dot(829, 177, teal)
    text(842, 183, "C согласован со средними", 16, muted)
    text(636, 222, "Модель", 16, muted)

    def count(v):
        return 785 + 10.8 * (v - 2050)

    for i in (2050, 2060, 2070, 2080):
        line(count(i), 241, count(i), 451, grid)
        text(count(i), 475, i, 15, muted, 400, "middle")
    for j, key in enumerate(coefs):
        y = 258 + j * 44
        text(646, y + 6, key, 18, ink, 700)
        left, right = raw["joint"][key][0], raw["support"][key][0]
        line(count(left), y, count(right), y, muted, 2)
        for v, c, dy in [(left, teal, 4), (right, blue, -4)]:
            dot(count(v), y + dy, c)
        text(count(left) - 13, y + 10, left, 15, teal, 700, "end")
        text(count(right) + 13, y + 1, right, 15, blue, 700)
    text(635, 516, "У модели 150 общий коэффициент снижает", 17, ink, 700)
    text(635, 540, "покрытие на 26 наблюдений.", 17, ink, 700)
    text(
        33,
        594,
        "Кривые показаны и вне диапазона средних. Подсчёт по прямоугольникам ошибок не определяет вероятность модели.",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    (ROOT / "comparison.svg").write_text(figure())
