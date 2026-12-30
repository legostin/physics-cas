"""Every subset of two pentagons and the finite set of exceptional cases."""

from collections import Counter
from fractions import Fraction as Q

from physics_cas.polygon_orbit import check, moment, witness


def classify(i, j):
    parts = [[u >> k & 1 for k in range(5)] for u in (i, j)]
    if not i and not j:
        return "empty"
    if any(map(Q, witness(parts))):
        return "power"
    if any(map(Q, moment(parts)[1])):
        return "product"
    return "protected"


def figure(results, metadata):
    ink, grey, teal, line = "#15324a", "#475f73", "#006d63", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Когда симметрия запрещает смешивание полей?</title>',
        '<desc id="d">По одной клетке на каждое подмножество десяти окружностей. Среди 1023 непустых вариантов симметрия защищает 123. Для 900 других случаев программа нашла явный смешанный член.</desc>',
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

    text(56, 48, "100    /    СИММЕТРИЯ ДВУХ ПЯТИУГОЛЬНИКОВ", 15, teal, 700)
    text(56, 92, "Какие наборы окружностей защищают оси колебаний?", 31, ink, 700)
    text(
        56,
        127,
        "Каждая клетка задаёт один подтор. Поле на нём симметрично по доступным окружностям, все копии одинаковы.",
        17,
        grey,
    )
    gold = "#bd791c"
    tint = "#c3ceda"
    palette = {"protected": teal, "empty": "#fbfcfa", "product": gold, "power": tint}
    words = sorted(range(32), key=lambda j: (j.bit_count(), j))
    counts = Counter()
    x0, y0 = 105, 202
    width = 13
    for row, j in enumerate(words):
        for col, i in enumerate(words):
            k = classify(i, j)
            counts[k] += 1
            rect(x0 + col * width, y0 + row * width, 12, 12, palette[k])
    start = 0
    for n, w in enumerate([1, 5, 10, 10, 5, 1]):
        along = (start + w / 2) * width
        text(x0 + along, 189, str(n), 15, ink, 600, "middle")
        text(x0 - 16, y0 + along + 5, str(n), 15, ink, 600, "middle")
        start += w
        if start < 32:
            path(f"M{x0 + width * start - 0.5} {y0} v415", "#fbfcfa", 2)
            path(f"M{x0} {y0 + width * start - 0.5} h415", "#fbfcfa", 2)
    text(313, 163, "Число окружностей из первой пятёрки", 16, grey, 500, "middle")
    svg.append(
        f'<text x="48" y="409" font-size="16" fill="{grey}" text-anchor="middle" transform="rotate(-90 48 409)">Число окружностей из второй пятёрки</text>'
    )
    info = metadata["ten"]
    check(
        counts["protected"] == info["protected"]
        and counts["product"] == info["product_only"]
        and counts["power"] + counts["product"] == info["broken"]
    )
    text(575, 187, "1 023 непустых подмножества", 22, ink, 700)
    for j, (k, label, detail) in enumerate(
        [
            ("protected", "Защита симметрией", "Смешанная производная всегда равна нулю."),
            ("power", "Смешивание возможно", "Достаточно пятой степени суммы логарифмов¹."),
            ("product", "Дополнительный тест", "Эти случаи выявило произведение p₁ и p₄."),
        ]
    ):
        y = 241 + j * 79
        rect(575, y - 21, 24, 24, palette[k])
        text(615, y, str(counts[k]), 23, ink, 700)
        text(688, y, label, 20, ink, 600)
        text(615, y + 26, detail, 16, grey)
    path("M575 454H1144")
    text(575, 494, "Что меняет связь массы и объёма", 21, ink, 700)
    text(575, 531, "У всех четырёх геометрий из 089 вклады отдельных", 17, grey)
    text(575, 557, "подторов защищены. Связанный отклик из 083 даёт", 17, grey)
    text(575, 583, "ненулевое смешивание даже после их добавления.", 17, grey)
    check(results["demo"]["response"]["lower"] == "775/192")
    text(575, 623, "−∂²F / (∂A ∂B)  ≥  (775 / 192) (4λ²)⁵ в начале координат.", 18, teal, 700)
    text(
        56,
        677,
        "¹ В формулах используются угловые части логарифмов радиусов. Пустой набор в верхнем левом углу исключён.",
        15,
        grey,
    )
    return "\n".join([*svg, "</g></svg>", ""])
