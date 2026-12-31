"""Four incompatible sign choices for a quantized gravitational scale."""

from fractions import Fraction as Q
from html import escape


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Четыре минимума исключают четыре направления</title>',
        '<desc id="d">Слева энергия, квадрат связи и квадрат массы Планка. Справа указана пара строк для каждого выбора знаков и запас в миллионных долях.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{escape(str(s))}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    data = results["demo"]
    letters = "ABCD"

    def num(q, d=3):
        return f"{float(q):.{d}f}".replace(".", ",").replace("-", "−")

    def middle(interval):
        return sum(map(Q, interval)) / 2

    text(56, 58, "Четыре минимума исключают все направления", 35, ink, 700)
    text(
        57,
        96,
        "При движении по стрелкам S должна сохраняться или расти. В каждой из четырёх пар она падает.",
        19,
        grey,
    )
    path("M56 126 H1144")
    text(56, 175, "Квантованные секторы", 23, ink, 700)
    text(611, 175, "Гипотеза о росте S", 23, ink, 700)
    path("M570 151 V514")
    for x, s in [(176, "Энергия E"), (340, "ΔR, ppm"), (514, "S / S₀")]:
        text(x, 223, s, 17, grey, 600, "end")
    for x, s in [(626, "E"), (688, "R"), (792, "Пара"), (1025, "Запас, ppm")]:
        text(x, 223, s, 17, grey, 600, "middle")
    for i, row in enumerate(data["observations"]):
        y = 268 + 66 * i
        path(f"M56 {y - 28} H520")
        svg.append(f'<circle cx="75" cy="{y}" r="17" fill="{ink}"/>')
        text(75, y + 6, letters[i], 17, "#ffffff", 700, "middle")
        e, r, s = map(middle, row)
        text(176, y + 7, num(e, 2), 20, ink, 500, "end")
        text(340, y + 7, num(10**6 * (r - 1), 2), 20, ink, 500, "end")
        text(514, y + 7, num(s, 6), 20, teal, 700, "end")
    keys = ("++", "+-", "-+", "--")
    for i, k in enumerate(keys):
        w = data["orientations"][k]["obstruction"]
        m = Q(w["radius"]) * 10**6
        a, b = w["pair"]
        y = 268 + i * 66
        c = red if Q(w["radius"]) == Q(data["joint"][0]) else teal
        path(f"M610 {y - 28} H1144")
        for j, s in enumerate(k):
            text(626 + 62 * j, y + 8, "↑" if s == "+" else "↓", 29, ink, 600, "middle")
        text(792, y + 7, f"{letters[a]} → {letters[b]}", 21, ink, 600, "middle")
        rect(880, y - 7, 161, 14, "#e1e9eb")
        rect(880, y - 7, round(float(m) * 3.4, 2), 14, c)
        text(1140, y + 7, num(m, 3), 20, c, 700, "end")
    text(56, 520, "R = g₄² / g₄,₀²     ·     S = (M₄ ℓ₁₁)²", 18, grey)
    text(610, 520, "↑  увеличение      ↓  уменьшение", 18, grey)
    rect(56, 559, 1088, 122, "#ebf2f3")
    radius = num(10**6 * Q(data["joint"][0]), 4)
    text(
        80, 597, f"Самое чувствительное сравнение — C → A. Порог около {radius} ppm.", 21, ink, 700
    )
    text(
        80,
        633,
        "Запас показывает, насколько можно независимо сдвинуть каждое число, сохранив противоречие.",
        17,
        ink,
    )
    text(
        80,
        659,
        "Один ppm равен миллионной доле. Сдвиг ΔR отсчитывается от эталона, где R = 1.",
        17,
        ink,
    )
    svg.append("</g></svg>\n")
    return "\n".join(svg)
