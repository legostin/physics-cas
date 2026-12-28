"""Map every stationary offset to its phase class and necessary mass bound."""

from fractions import Fraction as Q
from math import ceil


def figure(results, audit):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Какие фазы сохраняют стационарную точку</title>',
        '<desc id="d">Двадцать пар фаз образуют четыре класса по пять перестановок. При равенстве шкал есть максимум, два седла и минимум, не проходящий тест часов.</desc>',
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

    blue, purple = "#2a67a0", "#804c85"
    z = results["allscan0"]
    r = z["branches"]
    colors = {"pp": red, "pm": blue, "mp": purple, "mm": teal}
    labels = {"maximum": "Максимум", "clock": "Отказ по часам", "saddle": "Седло"}

    def mark(x, y, key):
        c = colors[key]
        if key == "pp":
            svg.append(f'<circle cx="{x}" cy="{y}" r="9" fill="{c}"/>')
        elif key == "mm":
            rect(x - 9, y - 9, 18, 18, c)
        elif key == "mp":
            svg.append(f'<path d="M{x - 11} {y + 8}l11 -18l11 18Z" fill="{c}"/>')
        else:
            svg.append(f'<path d="M{x - 11} {y}l11 -11l11 11l-11 11Z" fill="{c}"/>')

    def fmt(a, n=5):
        return f"{float(a):.{n}f}".replace(".", ",")

    text(44, 52, "Можно ли сохранить вакуум, сдвинув фазы пяти радиусов?", 30, ink, 700)
    text(
        45,
        88,
        "Группа [10, 1, 4] при 0 &lt; λ ≤ 0,005. Вклад одного периодического безмассового скаляра без компенсации.",
        18,
        grey,
    )
    path("M45 115H1155")
    text(45, 155, "Стационарные сдвиги", 22, ink, 700)
    text(45, 190, "Вторая фаза, доли оборота", 16, grey)
    for i in range(11):
        color = grey if i == 0 else line
        path(f"M{91 + 37 * i} 214V534", color)
        path(f"M91 {534 - 32 * i}H461", color)
        if i % 2 == 0:
            text(91 + 37 * i, 561, fmt(i / 10, 1), 15, grey, 400, "middle")
            text(75, 539 - 32 * i, fmt(i / 10, 1), 15, grey, 400, "end")
    h = z["blocks"][1]["scheme"][2]
    for k in colors:
        for j in range(5):
            u = (2 * j + 5 * int(k[0] == "m")) % 10
            v = (2 * j * h + 5 * int(k[1] == "m")) % 10
            mark(91 + 37 * u, 534 - 32 * v, k)
    text(276, 598, "Первая фаза, доли оборота", 16, grey, 400, "middle")
    text(45, 636, "В каждом классе по пять перестановок.", 17, ink, 600)
    path("M507 136V639")
    text(542, 155, "Что происходит при одинаковых шкалах", 22, ink, 700)
    text(542, 190, "При M = H все четыре класса исключены.", 17, grey)
    text(542, 233, "Фазы", 16, grey)
    text(637, 233, "Причина", 16, grey)
    text(870, 233, "Верхняя граница M/H", 16, grey)
    path("M542 249H1154")
    for j, k in enumerate(colors):
        y = 284 + 54 * j
        mark(553, y - 5, k)
        text(581, y, "".join("+" if c == "p" else "−" for c in k), 20, colors[k], 700)
        text(637, y, labels[r[k]["verdict"]], 18, ink, 600)
        cap = Q(r[k]["comparison"]["upper"])
        path(f"M870 {y - 6} h{round(float(cap) * 10900, 2)}", colors[k], 9)
        text(1150, y, fmt(ceil(cap * 10**6) / 10**6, 6), 17, ink, 600, "end")
    path("M542 477H1154")
    text(542, 516, "Когда минимум пропадает у исходной пары ++", 20, ink, 700)
    for j, (name, hname) in enumerate((("base", "200 МэВ"), ("high", "20 ГэВ"))):
        d = audit[name]
        lo, hi = d["bracket_ev"]
        y = 563 + j * 42
        text(542, y, "H = " + hname, 17, grey)
        text(711, y, f"{lo}–{hi} эВ", 17, ink, 700)
        text(862, y, "Численная оценка " + fmt(d["heat_first_root_ev"], 2) + " эВ", 16, grey)
    path("M45 658H1155")
    text(
        45,
        694,
        "M — обратный опорный радиус. H — шкала исходного потенциала. Границы зависят от модели и условий теста часов.",
        16,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
