"""Show the two inequalities and their energy-domain restriction."""

from fractions import Fraction as Q
from math import log10


def figure(z):
    green, blue, rust = "#06766b", "#225b99", "#a04125"
    ink, grey, line = "#132e47", "#486276", "#ccdae1"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Знак контраста свободного падения по тройке измерений часов</title>',
        '<desc id="d">Измерений свободного падения здесь нет. Горизонтальные стрелки дают условные границы знака. Пример 20 ГэВ лежит вне основной области проверки.</desc>',
        '<rect width="1200" height="720" fill="#fcfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, color=ink, bold=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{bold}" text-anchor="{anchor}">{s}</text>'
        )

    def path(d, c=line, w=1, fill="none"):
        svg.append(f'<path d="{d}" stroke="{c}" stroke-width="{w}" fill="{fill}"/>')

    def dot(x, y, c, r=6):
        svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')

    text(44, 48, "Какой знак должен иметь контраст свободного падения", 30, ink, 700)
    text(
        45,
        81,
        "Тройка r009, r011, r033  ·  прогноз при допуске часов k = 2 и доле энергии до 1%  ·  измерений η здесь нет",
        17,
        grey,
    )
    path("M44 105H1156")
    text(45, 148, "Условия для 10¹⁸ C(η)", 22, ink, 700)
    text(730, 148, "Область проверки", 22, ink, 700)
    text(45, 178, "Стрелка указывает допустимую сторону границы.", 16, grey)
    text(730, 178, "В области движения вокруг нуля", 16, grey)
    for i in range(-2, 3):
        x = 372 + 125 * i
        path(f"M{x} 209V531", grey if i == 0 else line, 2 if i == 0 else 1)
        number = "0" if i == 0 else ("−" if i < 0 else "+") + f"0,0{abs(i)}"
        text(x, 555, number, 16, grey, 400, "middle")
    for j, (a, b, title) in enumerate(
        (
            ("negative", "positive", "Квадратичная модель"),
            ("strip", "mirror", "Периодическая, те же веса"),
            ("mean", "reverse", "Только общий центр времени"),
        )
    ):
        y = 263 + 108 * j
        text(46, y - 35, title, 17, ink, 600)
        for key, sign, c in [(a, -1, green), (b, 1, blue)]:
            v = Q(z["cases"][key]["top"]["minimum"])
            x = round(372 + sign * 12500 * v)
            end = 372 + sign * 298
            path(f"M{x} {y}H{end}", c, 5)
            path(f"M{end} {y - 8}l{sign * 12} 8 {-sign * 12} 8Z", c, 1, c)
            dot(x, y, c)
            label = ("≤ −" if sign < 0 else "≥ +") + f"0,{int(v * 100000):05d}"
            text(x - 12 * sign, y + 6, label, 17, c, 700, "start" if sign < 0 else "end")
    text(47, 597, "D от −7 до −5", 17, green, 700)
    text(672, 597, "D от +5 до +7", 17, blue, 700, "end")

    def xval(x):
        return round(788 + 86 * (log10(x) + 6))

    def yval(y):
        return round(534 - 52 * (log10(y) + 1))

    x0, x1 = xval(0.000065), xval(0.005)
    top, bot = yval(1e5), yval(0.1)
    path(
        f"M{x0} {top}H{x1}V{yval(200 * (0.000065 / 0.005) ** 1.5)}L{x0} {yval(200)}Z",
        green,
        1,
        "#d9f0eb",
    )
    for i, k in enumerate(("10⁻⁶", "10⁻⁵", "10⁻⁴", "10⁻³", "10⁻²")):
        x = xval(10 ** (i - 6))
        path(f"M{x} {top}V{bot}")
        text(x, bot + 25, k, 15, grey, 400, "middle")
    for i, k in enumerate(("0,1", "1", "10", "10²", "10³", "10⁴", "10⁵")):
        y = yval(10 ** (i - 1))
        path(f"M788 {y}H1132")
        text(773, y + 6, k, 15, grey, 400, "end")
    text(730, 211, "H, МэВ", 15, grey)
    text(1135, 584, "λ", 20, grey)
    text(1004, 250, "Проверено", 16, green, 700)
    for s, h, k, c in [
        (3.112649591790568e-6, 20000, "20 ГэВ", rust),
        (0.00006706000233291661, 200, "200 МэВ", green),
        (0.0006267361232350166, 7, "7 МэВ", green),
    ]:
        x, y = xval(s), yval(h)
        dot(x, y, c, 6)
        text(x + 10, y - 9, k, 15, c, 700)
    text(730, 613, "Оба масштаба логарифмические.", 15, grey)
    path("M44 638H1156")
    text(
        44,
        675,
        "Если k увеличить до 2,081, основная периодическая модель уже не даёт гарантии знака.",
        19,
        ink,
        600,
    )
    text(
        44,
        702,
        "Условная граница по одному тесту. Область за пределами проверки остаётся открытой.",
        16,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
