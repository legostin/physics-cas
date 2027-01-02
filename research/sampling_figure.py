"""A deterministic SVG of admissible directions and quartic sample budgets."""

from html import escape
from math import cos, pi, sin


def figure(results):
    ink, muted, sea, red = "#122f47", "#526779", "#067364", "#b14420"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="644" viewBox="0 0 1140 644" role="img" aria-labelledby="title desc">',
        '<title id="title">Сколько измерений нужно, чтобы отвергнуть полиномиальную связь?</title>',
        '<desc id="desc">Два сигнала. Для степени четыре требуется 15 измерений при ошибке 30 процентов, от 137 до 147 при 38 процентах. Порог лежит чуть выше 38,268 процента.</desc>',
        '<rect width="1140" height="644" fill="white"/>',
        '<g font-family="Arial,Helvetica,sans-serif">',
    ]

    def text(x, y, s, size=18, color=ink, anchor="start", bold=False):
        out.append(
            f'<text x="{x}" y="{y}" fill="{color}" font-weight="{700 if bold else 400}" font-size="{size}" text-anchor="{anchor}">{escape(s)}</text>'
        )

    def line(a, b, color, w=1):
        out.append(
            f'<path d="M{a[0]:.2f} {a[1]:.2f} L{b[0]:.2f} {b[1]:.2f}" stroke="{color}" stroke-width="{w}"/>'
        )

    def pt(a, r):
        return 268 + r * cos(a), 347 - r * sin(a)

    text(40, 49, "Когда шум может создать ложный закон", 35, bold=True)
    text(
        40,
        84,
        "Два показания на точку. Проверяем все полиномы суммарной степени до четырёх включительно.",
        20,
        muted,
    )
    text(40, 136, "Граница различимости", 23, bold=True)
    for i in range(4):
        line(pt(i * pi / 4, -165), pt(i * pi / 4, 165), ink, 2)
    for i in range(8):
        a = (2 * i + 1) * pi / 8
        x, y = pt(a, 148)
        out.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{148 * sin(pi / 8):.2f}" fill="#fce3d9" fill-opacity=".55" stroke="{red}" stroke-width="1.5"/>'
        )
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4.3" fill="{red}"/>')
        proj = pt(i * pi / 4, 148 * cos(pi / 8))
        line((x, y), proj, red, 2)
        out.append(f'<circle cx="{proj[0]:.2f}" cy="{proj[1]:.2f}" r="4" fill="{ink}"/>')
    text(268, 587, "При ρ = sin(π/8) любую точку можно", 18, ink, "middle")
    text(268, 613, "сдвинуть на одну из четырёх прямых.", 18, ink, "middle")
    line((510, 121), (510, 617), "#cbd9e1")
    text(545, 136, "Число измерений", 23, bold=True)
    for x, caption in [(547, "Погрешность ρ"), (900, "Нужно ≥"), (1095, "Хватает")]:
        text(x, 183, caption, 18, muted, "start" if x == 547 else "end", True)
    data = [("quartic", "30 %"), ("near", "38 %"), ("closer", "38,2 %"), ("large", "38,268 %")]
    for i, (name, err) in enumerate(data):
        y = 226 + 54 * i
        row = results[name]
        line((545, y - 30), (1096, y - 30), "#d5e1e8")
        text(547, y + 1, err, 23)
        for x, key in [(900, "lower"), (1095, "upper")]:
            text(x, y + 1, f"{row[key]:,}".replace(",", " "), 23, sea, "end", True)
    line((545, 412), (1096, 412), "#d5e1e8")
    text(547, 447, "Порог ≈ 38,268343 %", 23, red, bold=True)
    text(547, 478, "На пороге и выше не хватит даже всей траектории.", 18)
    text(547, 531, "Нижняя оценка верна для любой выборки.", 18, muted)
    text(547, 558, "Для верхней нужны сколь угодно большие значения", 18, muted)
    text(547, 585, "на каждом луче. По мере роста степени выбираем", 18, muted)
    text(547, 612, "следующий ряд достаточно далеко от начала.", 18, muted)
    return "\n".join([*out, "</g>", "</svg>", ""])
