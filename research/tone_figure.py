"""A comparison of certified caps and the associated conditional exclusions."""

from fractions import Fraction as Q
from math import ceil

from .tone_inputs import PERIODS


def figure(results, extra):
    ink, grey, teal, clay = "#153449", "#4a6375", "#06755e", "#be532d"
    pale = "#d5dfe0"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1130" height="620" viewBox="0 0 1130 620" role="img" aria-labelledby="title desc">',
        '<title id="title">Верхние границы колебаний и чувствительность к плотности поля</title>',
        '<desc id="desc">Для пяти периодов показано влияние неизвестного дрейфа и доли поля на число исключённых профилей.</desc>',
        '<rect width="1130" height="620" fill="#f8f9f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def text(x, y, s, sz=15, c=ink, w=400, anchor="start"):
        out.append(
            f'<text x="{x}" y="{y}" font-weight="{w}" font-size="{sz}" fill="{c}" text-anchor="{anchor}">{s}</text>'
        )

    def rect(x, y, u, h, c):
        out.append(f'<rect x="{x}" y="{y}" width="{u}" height="{h}" rx="2" fill="{c}"/>')

    text(32, 38, "071    /    ОПТИЧЕСКИЕ ЧАСЫ PTB     •     Yb⁺ / Sr", 16, teal, 700)
    text(32, 83, "Что исключают 94 сравнения двух часов?", 32, ink, 700)
    text(
        32,
        122,
        "Неизвестная фаза, окна измерений и допуски в три полные неопределённости",
        18,
        grey,
    )
    rect(552, 154, 1, 343, pale)
    text(32, 175, "Амплитуда δα/α", 22, ink, 700)
    text(32, 200, "Верхняя граница в единицах 10⁻¹⁸", 16, grey)
    text(587, 175, "Профили за пределом", 22, ink, 700)
    text(587, 200, "Из 2 266 при свободном дрейфе и 0,22 ≤ w ≤ 0,24", 16, grey)
    for x, label, c in [(32, "Смещение", teal), (196, "Смещение и дрейф", clay)]:
        rect(x, 222, 15, 12, c)
        text(x + 24, 233, label, 16, c, 600)
    text(32, 271, "Сутки", 14, grey)
    text(587, 271, "Сутки", 14, grey)
    text(687, 233, "Доля локальной опорной плотности", 15, grey, 500)
    for j, s in enumerate(["100 %", "10 %", "1 %"]):
        text(734 + 144 * j, 271, s, 16, ink, 700, "middle")
    for i, p in enumerate(PERIODS):
        y = 302 + i * 44
        for x in (80, 637):
            text(x, y + 5, str(p), 16, ink, 700, "end")
        for j, (k, c) in enumerate([("flat", teal), ("line", clay)]):
            value = Q(results[k + str(p)]["upper"])
            u = float(value)
            x = 102
            w = round(7.6 * u, 3)
            h = y - 14 + j * 17
            rect(x, h, w, 12, c)
            text(x + w + 7, h + 11, f"{ceil(100 * value) / 100:.2f}".replace(".", ","), 14, c, 600)
        for j, f in enumerate(("1", "1/10", "1/100")):
            n = extra["rejected_nominal_box"]["f" + str(p)][f][1]
            x = 734 + 144 * j
            rect(x - 69, y - 19, 138, 38, teal if n >= 1500 else "#bfe2d7" if n > 0 else "#e8edeb")
            text(
                x,
                y + 6,
                format(n, ",").replace(",", " "),
                18,
                "#fff" if n >= 1500 else ink,
                700,
                "middle",
            )
    rect(32, 517, 1066, 1, pale)
    limit = f"{ceil(100 * Q(extra['coverage']['single_loss'])) / 100:.2f}".replace(".", ",")
    text(
        32,
        551,
        f"Для периода 400 суток при потере одной произвольной строки сохраняется предел {limit} × 10⁻¹⁸.",
        17,
        ink,
        600,
    )
    text(
        32,
        584,
        "Числа относятся к монохроматическому полю фиксированной амплитуды. Нулевой сигнал допустим.",
        16,
        grey,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])
