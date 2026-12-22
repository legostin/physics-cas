"""Study 042. A shared background cancels, leaving disjoint one-sided bounds."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(path):
    plan = json.loads((path / "plan.json").read_text())
    data = json.loads((path / "controls.json").read_text())
    rule = plan["contrasts"]["axion|gravity"]
    navy, teal, rust, gray, grid = "#122e45", "#006f62", "#a43e1f", "#425d72", "#c8d4dc"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Знак взвешенной суммы показаний</title>',
        '<desc id="desc">У модели G сумма меньше минус 6,56. У модели A больше 0,64. Отмечены два синтетических контроля.</desc>',
        '<rect width="1200" height="790" fill="#f8fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=20, color=navy, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" fill="{color}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}"/>')

    def X(a):
        return round(600 + float(a) * 22, 2)

    def number(v, n=2):
        return f"{float(v):+.{n}f}".replace(".", ",").replace("-", "−")

    text(53, 48, "PHYSICS CAS     /     042     ·     СИНТЕТИЧЕСКИЙ ОПЫТ", 17, teal, True)
    text(50, 106, "Три измерения устраняют постоянный фон", 41, navy, True)
    text(
        53,
        151,
        "Y(z) — показание одного датчика при заданном квадрате частоты z = ω². Пространственная мода фиксирована.",
        20,
        gray,
    )
    line(53, 179, 1147, 179)
    text(53, 242, "S  =  5 Y(1,5)  −  4 Y(0,25)  −  Y(0,7)", 33, navy, True)
    text(53, 283, "Коэффициенты дают в сумме ноль. Любой общий сдвиг сокращается.", 20, gray)
    text(902, 235, "5 − 4 − 1 = 0", 28, teal, True)
    text(902, 277, "Фон устранён", 19, gray)
    line(53, 319, 1147, 319)
    text(53, 367, "Границы для S с учётом погрешностей", 26, navy, True)
    text(1147, 365, "●   контрольное измерение", 18, gray, False, "end")

    a, b = map(Q, rule["margins"])
    assert b > Q("6.56") and a > Q("0.64")
    svg.append(
        f'<rect x="{X(-b)}" y="399" width="{round(X(a) - X(-b), 2)}" height="195" fill="#e3eaf0"/>'
    )
    for i in range(-20, 21, 5):
        line(X(i), 399, X(i), 594, navy if not i else grid)
        text(X(i), 626, str(i).replace("-", "−"), 18, gray, False, "middle")
    line(72, 594, 1128, 594)
    for y, left, right, label, key, c, anchor in (
        (470, -24, -b, "G    S &lt; −6,56", "opened", rust, "end"),
        (539, a, 24, "A    S &gt; +0,64", "reverse", teal, "start"),
    ):
        line(X(left), y, X(right), y, c, 8)
        edge = X(right if anchor == "end" else left)
        end = X(left if anchor == "end" else right)
        delta = 16 if anchor == "end" else -16
        line(edge, y - 12, edge, y + 12, c, 4)
        svg.append(f'<path d="M{end} {y} l{delta} -11 v22 Z" fill="{c}"/>')
        text(edge, y - 25, label, 21, c, True, anchor)
        value = Q(data["contrast"][key])
        x = X(value)
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="10" stroke="#f8fafb" stroke-width="3" fill="{c}"/>'
        )
        text(x, y - 25, number(value), 21, c, True, "middle")
    text(53, 680, "G  ·  Пространственная связь", 22, rust, True)
    text(655, 680, "A  ·  Связь через производную по времени", 22, teal, True)
    line(53, 708, 1147, 708)
    text(
        53,
        752,
        "Усиление от ½. Ошибка каждого показания до 0,1. Серый промежуток исключён для обеих моделей.",
        20,
        gray,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    out = Path(sys.argv[1])
    write_file(out / "comparison.svg", chart(out))
