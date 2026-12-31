"""Two exact bounds on a geometric normalisation of the gauge coupling."""

import json
from fractions import Fraction as Q

from .tradeoff_inputs import OUT


def figure(results, metadata):
    census = json.loads((OUT / "census.json").read_text())
    witness = census["max_r"]
    curve = results["demo"]["winner"]["curve"]
    limit = results["demo"]["penalty"]["accepted"]["coefficient"]

    def floor(r):
        u, v = [sum(float(Q(x)) * r**i for i, x in enumerate(row)) for row in curve]
        return 16 * v / (u + v)

    def near(r):
        return 16 / (1 + limit * (1 - 104 * r))

    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Связь вакуумной энергии и калибровочной связи</title>',
        '<desc id="d">Тёмно-зелёная нижняя граница растёт с долей энергии. Вблизи одной сто четвёртой вторая оценка поднимается до 16. Закрашенная полоса содержит все допустимые значения, её заполнение физическими решениями не доказано.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{s}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    text(54, 46, "PHYSICS CAS  /  115     ·     ВЕДУЩИЙ ПОТЕНЦИАЛ", 15, teal, 700)
    text(52, 93, "Как энергия ограничивает калибровочную связь", 34, ink, 700)
    text(
        54,
        128,
        "По горизонтали — r = V / 𝒟 в промилле. По вертикали — s, квадрат связи с учётом пяти периодов.",
        18,
        grey,
    )
    stop = 1 / 104

    def y(v):
        return 523 - (v - 12) * 76

    for j, (start, x0, x1, ticks) in enumerate(
        ((0, 91, 690, [0, 2, 4, 6, 8]), (0.0094, 812, 1137, [9.4, 9.45, 9.5, 9.55]))
    ):

        def x(r, start=start, left=x0, right=x1):
            return left + (r - start) / (stop - start) * (right - left)

        def point(r, f):
            return f"{x(r):.2f},{y(f(r)):.2f}"

        text(x0 - 20, 181, ("Весь диапазон", "Вблизи 1/104")[j], 22, ink, 700)
        vals = [start + (stop - start) * (1 - (1 - i / 400) ** 2) for i in range(401)]
        pts = " ".join(point(r, lambda u: max(floor(u), near(u))) for r in vals)
        svg.append(f'<polygon points="{x0},{y(16)} {pts}" fill="#d8eee6"/>')
        for v in range(12, 17):
            path(f"M{x0} {y(v)}H{x1}", line)
            text(x0 - 13, y(v) + 6, str(v), 15, grey, 500, "end")
        for t in ticks:
            z = x(t / 1000)
            path(f"M{z:.2f} 523v6", grey)
            text(z, 550, str(t).replace(".", ","), 15, grey, 500, "middle")
        path(f"M{x0} 219H{x1}V523", ink, 1.9, 'stroke-dasharray="7 5"')
        path("M" + " L".join(point(r, floor) for r in vals), teal, 3)
        path("M" + " L".join(point(r, near) for r in vals if near(r) >= 12), red, 3)
        text(x1, 550, "9,615…", 15, ink, 600, "middle")
        if j == 0:
            c = x(float(witness["r"]))
            h = y(float(witness["s"]))
            path(f"M{c:.1f} {h:.2f}v35h18", ink, 1.5)
            svg.append(f'<circle cx="{c:.1f}" cy="{h:.2f}" r="6" fill="{ink}"/>')
            text(c + 25, h + 35, "Максимум V / 𝒟", 15, ink, 700)
            text(c + 25, h + 56, "в переписи, s ≈ 15,993", 15, ink)
            a = x(1 / 190)
            path(f"M{a:.2f} 523V{y(floor(1 / 190))}", grey, 1.3, 'stroke-dasharray="4 4"')
            svg.append(f'<circle cx="{a:.2f}" cy="{y(floor(1 / 190)):.2f}" r="5" fill="{teal}"/>')
            text(a - 9, 436, "s &gt; 12,8 при V / 𝒟 ≥ 1/190", 15, teal, 700, "end")
        else:
            text(840, 277, "s &lt; 16", 19, ink, 700)
            text(840, 305, "для всех минимумов", 15, grey)
    for i, (c, name) in enumerate(
        (
            (teal, "Оценка из устойчивости"),
            (red, "Оценка для малых 1 − 104r"),
            (ink, "Верхняя граница"),
        )
    ):
        a = (65, 449, 862)[i]
        path(f"M{a} 593h35", c, 3, 'stroke-dasharray="7 4"' if i == 2 else "")
        text(a + 46, 599, name, 17, ink, 500)
    rect(53, 625, 1091, 65, "#e9f0f1")
    text(74, 652, "Все положительные минимумы должны лежать в зелёной области.", 18, ink, 700)
    text(
        74,
        677,
        "Она показывает необходимые условия. Неизвестно, какие её точки реализуются.",
        16,
        grey,
    )
    return "\n".join(svg + ["</g></svg>", ""])
