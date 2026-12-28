"""Log-scale comparison of conditional reduced Planck ceilings."""

from math import ceil, log10


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Верхние границы приведённой шкалы гравитации</title>',
        '<desc id="d">Сравнение пределов для четырёх чисел окружностей, всех фаз, исходных минимумов и гравитонной башни при дополнительном условии на вклад вещества.</desc>',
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

    purple = "#6445a1"
    count = sum(1 for t in results["fitplusscan0"]["rows"] if "spectrum" in t)
    text(54, 48, "PHYSICS CAS      /      092      •      СПЕКТР И ЧАСЫ", 16, teal, 700)
    text(54, 102, "Какую шкалу гравитации допускает модель", 36, ink, 700)
    text(
        54,
        139,
        "Строгие верхние границы коэффициента действия в приведённой нормировке, МэВ",
        21,
        grey,
    )
    items = [
        ("reduced", "Все фазы", red),
        ("initial", f"Исходные минимумы ({count} из 64)", teal),
        ("coupled", "Только гравитон и H ≤ M̄ᴅ", purple),
    ]
    for x, (_, s, col) in zip([54, 284, 730], items, strict=True):
        rect(x, 173, 16, 16, col)
        text(x + 27, 188, s, 18, ink, 600)
    x0 = 151

    def xpos(value):
        return x0 + 163 * log10(value / 1e5)

    for j in range(6):
        x = xpos(10 ** (5 + j))
        path(f"M{x} 250 V577")
        text(x, 234, ["0,1", "1", "10", "100", "1 000", "10 000"][j], 16, grey, 500, "middle")
    text(54, 234, "n", 19, ink, 700)
    for i, (n, case) in enumerate(sorted(metadata["ceilings_ev"].items())):
        y = 286 + i * 84
        text(54, y + 6, n, 24, ink, 700)
        for j, (key, _, color) in enumerate(items):
            v = case[key]
            x = xpos(v)
            row = y + 23 * (j - 1)
            path(f"M{x0} {row} H{x:.2f}", color, 4)
            svg.append(f'<circle cx="{x:.2f}" cy="{row}" r="5" fill="{color}"/>')
            precision = 2 if v < 100000000 else 1 if v < 1000000000 else 0
            val = ceil(v * 10**precision / 10**6) / 10**precision
            label = f"{val:,.{precision}f}".replace(",", " ").replace(".", ",")
            text(x + 13, row + 6, label, 17, color, 650)
        if i < 3:
            path(f"M53 {y + 42} H1140")
    path("M53 594 H1145", ink)
    text(
        54,
        628,
        "n — число компактных окружностей. На оси каждый шаг означает увеличение в 10 раз.",
        18,
        ink,
        600,
    )
    text(
        54,
        660,
        "Для всех строк H ≤ 20 ГэВ. Доля энергии полей ≤ 1 %. Данные часов рассматриваются как интервалы.",
        17,
        grey,
    )
    text(
        54,
        688,
        "Левее отметки могут остаться и другие противоречия. Числа округлены вверх.",
        17,
        grey,
    )
    return "\n".join(svg + ["</g></svg>", ""])
