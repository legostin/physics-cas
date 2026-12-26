"""Plot the cost of fitting and the cost of reusing the very same parameters."""

from fractions import Fraction as Q
from math import log2

from .sweep_inputs import SPLITS


def figure(extra, meta):
    ink, muted, green, clay, line = "#142f48", "#476578", "#06745e", "#bb4d2e", "#d6e0df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="632" viewBox="0 0 1120 632" role="img" aria-labelledby="title desc">',
        '<title id="title">Поиск периода и проверка прогноза на более поздних измерениях</title>',
        '<desc id="desc">Слева 181 проверенный период на всём ряде. Справа величина ошибки на данных, которые не участвовали в выборе модели.</desc>',
        '<rect width="1120" height="632" fill="#f8f9f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def text(x, y, title, n=15, c=ink, w=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{n}" font-weight="{w}" fill="{c}" text-anchor="{a}">{title}</text>'
        )

    def rect(x, y, width, h, c):
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="{h}" rx="2" fill="{c}"/>')

    def num(v):
        return f"{float(Q(v)):.2f}".replace(".", ",")

    text(34, 39, "072    /    ПРОВЕРКА ПРОГНОЗА     •     Yb⁺ / Sr", 16, green, 700)
    text(34, 85, "Помогает ли найденный период предсказывать?", 32, ink, 700)
    text(
        34,
        123,
        "Цена ошибки — наибольшее по строкам отклонение в единицах полной неопределённости. Меньше лучше.",
        16,
        muted,
    )
    rect(544, 153, 1, 389, line)
    text(34, 182, "На всех 94 измерениях", 22, ink, 700)
    text(34, 211, "Верхняя оценка ошибки для 181 периода", 16, muted)
    text(573, 182, "На следующих измерениях", 22, ink, 700)
    text(573, 211, "Слева указано число строк для подбора параметров", 16, muted)

    def xy(p, v):
        return round(88 + 410 * log2(float(Q(p)) / 100) / 4, 2), round(
            477 - (float(Q(v)) - 1.85) * 630, 2
        )

    for k in ["1.90", "2", "2.1", "2.2"]:
        y = xy(100, k)[1]
        text(75, y + 5, num(k), 14, muted, 400, "end")
        rect(88, y, 410, 1, line)
    for p in [100, 200, 400, 800, 1600]:
        x = xy(p, 2)[0]
        text(x, 501, str(p), 14, muted, 400, "middle")
        rect(x, 256, 1, 224, line)
    base = xy(100, extra["null"])[1]
    svg.append(
        f'<path d="M88,{base} H498" stroke="{green}" stroke-width="2.5" stroke-dasharray="6 4"/>'
    )
    text(91, base - 9, "Дрейф", 15, green, 600)
    scores = meta["splits"]["94"]["scores"]
    for p, v in scores.items():
        x, y = xy(p, v)
        svg.append(f'<circle cx="{x}" cy="{y}" r="2.45" fill="{clay}"/>')
    m = extra["winner"]
    x, y = xy(m, scores[m])
    svg.append(f'<circle cx="{x}" cy="{y}" r="6" fill="none" stroke="{ink}" stroke-width="2"/>')
    text(x + 18, y + 6, num(m) + " суток", 15, ink, 600)
    text(294, 533, "Период колебания, сутки", 15, muted, 400, "middle")
    for x, c, s in [(695, green, "Дрейф"), (841, clay, "Дрейф и колебание")]:
        rect(x, 235, 15, 11, c)
        text(x + 22, 246, s, 15, c, 600)
    for i, n in enumerate([*SPLITS, "Сигнал"]):
        y = 277 + 35 * i
        if i == len(SPLITS):
            y += 12
        r = extra["injection"] if n == "Сигнал" else extra["held"][str(n)]
        text(666, y + 6, str(n), 15, ink, 600, "end")
        for j, (h, c) in enumerate(
            [(r["null"], green), (r["test"][0] if n != "Сигнал" else r["test"][1], clay)]
        ):
            width = round(41 * float(Q(h)), 2)
            rect(683, y - 12 + 15 * j, width, 11, c)
            text(690 + width, y - 2 + 15 * j, num(h), 13, c, 600)
    rect(574, 505, 512, 1, line)
    rect(34, 562, 1052, 1, line)
    text(
        34,
        591,
        "На реальных данных показана нижняя граница ошибки гармоники. Во всех семи случаях она выше ошибки дрейфа.",
        15,
        ink,
        600,
    )
    text(
        34,
        615,
        "В последней строке сигнал добавлен искусственно. Даже верхняя граница ошибки модели с колебанием ниже.",
        15,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])
