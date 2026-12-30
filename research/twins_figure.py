"""Exact sign domains and the finite-window bound on the optical signal."""

from fractions import Fraction as Q
from math import pi, sin
from xml.sax.saxutils import escape


def figure(results, audit):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Почему две геометрии трудно различить</title>',
        '<desc id="d">Разность энергий меняет знак при переходе через линии совпадения радиусов. Возле нуля она начинается с шестой степени полей.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{escape(s)}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    text(52, 43, "PHYSICS CAS     /     ИССЛЕДОВАНИЕ 102", 15, teal, 700)
    text(52, 94, "Две геометрии с одинаковыми малыми колебаниями", 34, ink, 700)
    text(
        52,
        132,
        "Среди 64 вариантов одной группы ровно две пары совпадают до пятой степени по полям.",
        19,
        grey,
    )
    path("M52 161H1148")
    text(52, 205, "Разность энергий B − A", 23, ink, 700)
    text(52, 234, "Точные области знака при 0 < λ ≤ 1/200", 17, grey)
    x0, y0, w, h = 122, 268, 384, 320
    for j in range(10):
        for i in range(2):
            sign = sin((9 - 2 * j) * pi / 2) * (2 * i - 1)
            color = teal if sign > 0 else red
            rect(x0 + i * w // 2 + 1, y0 + j * h // 10 + 1, w // 2 - 2, h // 10 - 2, color)
            text(
                x0 + (2 * i + 1) * w // 4,
                y0 + 22 + j * h // 10,
                "+" if sign > 0 else "−",
                22,
                "white",
                600,
                "middle",
            )
    for i in range(3):
        text(x0 + i * w // 2, y0 + h + 25, ["−π/2", "0", "π/2"][i], 16, grey, 400, "middle")
    for i in (0, 3, 5, 7, 10):
        text(
            x0 - 12,
            y0 + i * h // 10 + 5,
            {0: "π/2", 3: "π/5", 5: "0", 7: "−π/5", 10: "−π/2"}[i],
            16,
            grey,
            400,
            "end",
        )
    text(x0 + w + 16, y0 + h + 25, "x", 18, ink, 600)
    text(x0 - 2, y0 - 10, "y", 18, ink, 600, "end")
    text(52, 653, "На белых линиях наборы радиусов совпадают.", 16, grey)
    text(52, 681, "При переходе через x = 0 знак меняется.", 16, grey)
    path("M565 194V676")
    text(604, 205, "Первое различие в энергии", 23, ink, 700)
    text(604, 238, "ΔC = положительный множитель × sin⁵(2x) sin(10y)", 17, ink)
    text(604, 272, "При фиксированном y вклад убывает как x⁵.", 16, grey, 500)
    path("M616 351H1136 M876 286V416")
    for j in (-1, 1):
        pts = []
        for i in range(101):
            a = j * i / 100
            pts.append(f"{876 + 250 * a:.2f} {351 - 58 * sin(pi * a / 2) ** 5:.2f}")
        path("M" + " L".join(pts), red if j < 0 else teal, 3.5)
    text(876, 374, "0", 15, grey, 400, "middle")
    text(626, 340, "−π/4", 15, grey)
    text(1126, 374, "π/4", 15, grey, 400, "end")
    text(1147, 356, "x", 17, ink, 500, "end")
    text(604, 441, "При y = π/20 показана зависимость sin⁵(2x).", 16, grey)
    text(604, 488, "Насколько могут разойтись часы", 23, ink, 700)
    text(604, 517, "Верхняя граница разности отношений частот", 16, grey)
    for i, (k, s) in enumerate((("late", "102 окна"), ("early", "94 окна"))):
        q = Q(results[k]["motion"]["signal_max"])
        label = str(-(-q * 10**13 // 1))
        label = label[0] + "," + label[1:] + " · 10⁻²⁹"
        y = 545 + 43 * i
        text(604, y + 16, s, 16, ink, 600)
        rect(719, y, round(240 * float(q) / 5e-11, 2), 20, teal if i == 0 else grey)
        text(995, y + 16, label, 18, ink, 700)
    text(604, 653, "Параметры одинаковы внутри каждой пары.", 16, grey)
    text(604, 681, "До 3 600 суток в обе стороны от опорной даты.", 16, grey)
    return "\n".join([*svg, "</g></svg>", ""])
