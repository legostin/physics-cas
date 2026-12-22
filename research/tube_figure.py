"""Plot the common geometry's three local optical responses and held-out bands."""

import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(folder):
    r = json.loads((folder / "mixed.json").read_text())
    a = float(Q(r["validation"]["mixture"]["electric_fraction"]))
    l, z = (math.sqrt(float(Q(s))) for s in r["validation"]["squared"])
    trial = json.loads((folder / "noisyMixed.json").read_text())["plan"]["trials"]["middle"]
    factor = float(Q(r["input"]["points"]["middle"][2]))
    blue, green, red, ink, muted, grid = (
        "#2859a0",
        "#00735e",
        "#ac4220",
        "#102e43",
        "#476076",
        "#cbd9df",
    )
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Как измерение отличает три модели</title>',
        '<desc id="desc">В середине профиля электрическая модель даёт 15/32, магнитная 32/15. Синтетический отклик 5/2 совместим со смешанным полем.</desc>',
        '<rect width="1200" height="790" fill="#f8fafb"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def text(x, y, s, size=20, color=ink, bold=False, anchor="start"):
        weight = "bold" if bold else "normal"
        out.append(
            f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" fill="{color}" font-weight="{weight}" font-size="{size}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        out.append(
            f'<path d="M{x:.2f},{y:.2f} L{u:.2f},{v:.2f}" stroke="{color}" stroke-width="{width}"/>'
        )

    def dot(x, y, color=ink):
        out.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" stroke="white" stroke-width="2" fill="{color}"/>'
        )

    text(54, 54, "Одна геометрия, три оптических отклика", 35, ink, True)
    text(
        54,
        90,
        "Синтетический опыт 045    /    Положение задано значением скалярного поля",
        21,
        muted,
    )
    text(55, 141, "Коэффициент связи H", 21, ink, True)
    X = lambda v: 108 + 680 * v
    V = lambda h: 474 - 120 * h
    for h in (0, 0.5, 1, 1.5, 2, 2.5):
        line(X(0), V(h), X(1), V(h), grid if h != 1 else muted)
        text(89, V(h) + 6, f"{h:g}".replace(".", ","), 17, muted, anchor="end")
    for v in (0, 0.2, 0.5, 0.8, 1):
        line(X(v), V(0), X(v), V(2.65))
        text(X(v), 500, f"{v:g}".replace(".", ","), 18, ink, v == 0.5, "middle")
    text(X(1) + 25, 501, "φ", 20, ink, True)

    def values(y):
        t = y * (1 - y)
        w = (2 - 4 * t - t * t) / 2
        return w, 1 / w, 2 * (1 - a) / (w + math.sqrt(w * w - 4 * a * (1 - a)))

    for i, color in enumerate((blue, green, red)):
        pts = " ".join(f"{X(j / 250):.2f},{V(values(j / 250)[i]):.2f}" for j in range(251))
        out.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="4"/>')
        dot(X(0.5), V(values(0.5)[i]), color)
    text(850, 154, "В точке φ = ½", 22, ink, True)
    for i, (name, num, color) in enumerate(
        [
            ("Смешанное поле", "5/2  =  2,50", red),
            ("Магнитное", "32/15  ≈  2,13", green),
            ("Электрическое", "15/32  ≈  0,47", blue),
        ]
    ):
        y = 211 + 90 * i
        line(850, y - 7, 879, y - 7, color, 4)
        text(893, y, name, 20, color, True)
        text(893, y + 32, num, 24, ink)
    line(54, 529, 1146, 529)
    text(54, 569, "Проверка на новом фоне при Q = 2 и r = 2", 24, ink, True)
    text(
        54, 605, "Два прогноза с погрешностью исходного профиля и интервал измеренного H", 20, muted
    )
    x = lambda v: 85 + 377 * v
    for v in (0, 0.5, 1, 1.5, 2, 2.5):
        line(x(v), 695, x(v), 712, muted)
        text(x(v), 739, f"{v:g}".replace(".", ","), 18, muted, anchor="middle")
    line(x(0), 705, x(2.75), 705, muted)
    for k, name, color in (
        ("electric", "Электрический", blue),
        ("magnetic", "Магнитный", green),
        ("reading", "Контроль", red),
    ):
        if k == "reading":
            lo, hi = l, z
        else:
            lo, hi = (float(Q(s)) for s in trial["outer"][k])
        line(x(lo), 673, x(hi), 673, color, 10)
        for edge in (lo, hi):
            line(x(edge), 661, x(edge), 685, color, 2)
        text(x((lo + hi) / 2), 650, name, 18, color, True, "middle")
    text(
        54,
        770,
        f"Множитель ошибки каждого из двух каналов   {factor:.2f}".replace(".", ","),
        17,
        muted,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(folder / "comparison.svg", chart(folder))
