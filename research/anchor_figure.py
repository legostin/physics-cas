"""Plot conditional energy bounds and a prospective second difference separately."""

from fractions import Fraction as Q
from math import log10

from .anchor_forecast import nominal


def figure(r, extra, trial):
    ink, muted, green, orange, blue, line = (
        "#132f43",
        "#456375",
        "#04705f",
        "#b44422",
        "#345999",
        "#d0dedc",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1232" height="714" viewBox="0 0 1232 714" role="img" aria-labelledby="title desc">',
        '<title id="title">Энергия общего поля и три будущих сравнения часов</title>',
        '<desc id="desc">Слева условные нижние границы энергии. Справа два модельных прогноза переменной части отношения частот на три даты 2027 года.</desc>',
        '<rect width="1232" height="714" fill="#f8f9f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def text(x, y, t, n=15, c=ink, w=400, a="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{n}" fill="{c}" font-weight="{w}" text-anchor="{a}">{t}</text>'
        )

    def stroke(x, y, z, v, c=line, w=1):
        svg.append(f'<path d="M{x:.2f} {y:.2f} L{z:.2f} {v:.2f}" stroke="{c}" stroke-width="{w}"/>')

    def mark(x, y, c, rad=5):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{rad}" fill="{c}" stroke="#f8f9f6" stroke-width="1.5"/>'
        )

    text(34, 37, "075     /     ПОЛЯ, ЧАСЫ И СВОБОДНОЕ ПАДЕНИЕ", 16, green, 700)
    text(34, 82, "Две модели согласуются с данными и дают разные прогнозы", 31, ink, 700)
    text(
        34,
        116,
        "Обе проходят 94 сравнения PTB и 19 отрезков MICROSCOPE в выбранных допусках. Существование поля не установлено.",
        16,
        muted,
    )
    stroke(34, 142, 1198, 142)
    stroke(600, 168, 600, 592)
    text(34, 183, "Сколько нужно энергии", 23, ink, 700)
    text(34, 214, "Доля от 0,4 ГэВ/см³   ·   логарифмическая шкала", 15, muted)

    def pos(z):
        return 64 + 158 * (log10(float(Q(z))) + 8)

    for i, t in enumerate(("10⁻⁸", "10⁻⁷", "10⁻⁶", "10⁻⁵")):
        x = 64 + 158 * i
        stroke(x, 249, x, 476)
        text(x, 243, t, 14, muted, 400, "middle")
    for row, (key, label) in enumerate(
        (
            ("standard", "Основная граница, k = 2"),
            ("full", "Без точных дат спутника"),
            ("tight", "По две потери в каждом опыте, k = 1,8"),
            ("trial", "Модель с периодом 274 тыс. лет"),
        )
    ):
        y = 286 + 58 * row
        z = (
            extra["witness"]["fraction_upper"]
            if key == "trial"
            else r[key]["test"]["levels"][-1]["tests"][-1]["fraction_lower"]
        )
        col = blue if key == "trial" else green
        text(34, y - 11, label, 15, ink)
        text(
            563,
            y - 11,
            f"{float(Q(z)):.3g}".replace(".", ",").replace("e-0", "e−"),
            15,
            col,
            700,
            "end",
        )
        stroke(64, y + 5, 538, y + 5)
        if key != "trial":
            stroke(64, y + 5, pos(z), y + 5, orange, 3)
        mark(pos(z), y + 5, col, 6)
    text(34, 515, "Оранжевый отрезок исключён при указанных условиях.", 15, muted)
    text(34, 541, "Синяя точка — конкретный пример подгонки.", 15, muted)
    text(34, 567, "При k = 3 данные часов допускают нулевой сигнал.", 15, muted)

    text(634, 183, "Когда проверить прогноз", 23, ink, 700)
    text(634, 214, "Переменная часть отношения частот   ·   единица 10⁻¹⁸", 15, muted)
    times = [float(Q(x)) for x in trial["plan"]["times"]]
    for v in (8, 0, -8):
        y = 344 - 11 * v
        stroke(672, y, 1185, y, muted if not v else line)
        text(662, y + 5, str(v).replace("-", "−"), 14, muted, 400, "end")
    for j, x in enumerate((701, 927, 1153)):
        stroke(x, 240, x, 450, line)
        text(x, 475, ("9 марта", "13 мая", "17 июля")[j], 15, ink, 600, "middle")
    for j, m in enumerate(trial["inputs"]):
        col = (blue, green)[j]
        pts = []
        for k in range(261):
            x = 701 + 452 * k / 260
            y = 344 - 11 * nominal(m, times[0] + k / 2)
            pts.append(f"{x:.2f},{y:.2f}")
        svg.append(
            f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="2.8"/>'
        )
        for x, t in zip((701, 927, 1153), times, strict=True):
            mark(x, 344 - 11 * nominal(m, t), col, 6)
        y = 535 + 30 * j
        mark(647, y - 5, col, 6)
        v = sum(float(Q(x)) for x in trial["plan"]["intervals"][j + 1]) / 2
        text(663, y, ("131 сутки и 274 тыс. лет", "130,7 суток и 6 000 суток")[j], 16, col, 600)
        text(1186, y, f"{v:+.2f}".replace(".", ",").replace("-", "−"), 18, col, 700, "end")
    text(1186, 506, "Центр минус среднее двух крайних", 14, muted, 400, "end")
    stroke(34, 604, 1198, 604)
    text(
        34,
        642,
        "Для проверки в 2027 году нужны три измерения Yb⁺ E3 / Sr с полушириной меньше 3,82 × 10⁻¹⁸ каждое.",
        18,
        ink,
        700,
    )
    text(
        34,
        677,
        "Предполагаются точные центры суточных окон, общий линейный дрейф и сохранение фаз. Будущие точки на графике расчётные.",
        15,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])
