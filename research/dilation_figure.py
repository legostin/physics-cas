"""Two measurements in each of three separately certified minima."""

from fractions import Fraction as Q
from math import log10


def figure(results, metadata):
    ink, grey, teal, line = "#15324a", "#475f73", "#006d63", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Калибровочная связь и энергия трёх минимумов</title>',
        '<desc id="d">Ведущий потенциал. Энергии занимают четыре порядка величины. Квадрат калибровочной связи отличается менее чем на девять процентов от исходного примера.</desc>',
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

    def label(x):
        return x.replace(".", ",")

    text(56, 51, "Энергия и калибровочная связь в одном минимуме", 32, ink, 700)
    text(57, 89, "Три набора квантованных потоков в ведущем потенциале M-теории", 21, grey)
    path("M56 114H1144")
    text(57, 153, "Сектор", 20, ink, 700)
    text(352, 153, "Энергия в 10⁻³⁶ M₄⁴", 20, ink, 700)
    text(869, 153, "Изменение g₄²", 20, ink, 700)
    text(57, 183, "Потоки (x, y, G)", 16, grey)
    text(352, 183, "Логарифмическая шкала", 16, grey)
    text(869, 183, "От исходного значения", 16, grey)
    for i, v in enumerate(["0,001", "0,01", "0,1", "1", "10", "100"]):
        x = 352 + 86 * i
        path(f"M{x} 216V488", line, 1)
        text(x, 516, v, 16, grey, 400, "middle")
    for i in range(3):
        x = 870 + 128 * i
        path(f"M{x} 216V488", line, 1)
        text(x, 516, f"{5 * i} %", 16, grey, 400, "middle")
    for i, (key, name, color) in enumerate(
        [
            ("origin", "Исходный пример", ink),
            ("middle", "Исследование 108", grey),
            ("small", "Исследование 109", teal),
        ]
    ):
        y = 262 + 95 * i
        row = results[key]["row"]
        x, y1, z = row["flux"]
        text(57, y - 6, name, 19, color, 700)
        text(57, y + 22, f"({x}, {y1}, {z})".replace("-", "−"), 17, grey)
        e = float(Q(row["energy"][0]))
        pos = round(352 + 86 * (log10(e) + 3), 2)
        path(f"M352 {y}H782", line, 1.5)
        svg.append(f'<circle cx="{pos}" cy="{y}" r="7" fill="{color}"/>')
        text(
            pos - 16 if pos > 660 else pos + 16,
            y - 10,
            label(f"{e:.5g}"),
            18,
            color,
            700,
            "end" if pos > 660 else "start",
        )
        q = (
            0
            if i == 0
            else 100 * (float(Q(metadata["relative_to_origin"][key]["gauge_squared"][0])) - 1)
        )
        pos = round(870 + 25.6 * q, 2)
        path(f"M870 {y}H1126", line, 1.5)
        rect(870, y - 4, pos - 870, 8, color)
        svg.append(f'<circle cx="{pos}" cy="{y}" r="6" fill="{color}"/>')
        text(870, y - 14, label(f"+{q:.2f} %") if i else "0 %", 18, color, 700)
    rect(56, 550, 1088, 119, "#e7f3f0")
    factor = float(Q(metadata["middle_over_small_energy"][0]))
    text(
        80,
        588,
        f"Положительная энергия уменьшилась ещё в {label(f'{factor:.1f}')} раза",
        22,
        teal,
        700,
    )
    text(
        80,
        622,
        "Знак самой малой энергии чувствителен к поправкам порядка 0,069 миллионной доли",
        18,
        ink,
    )
    text(80, 647, "местного вклада Казимира. Неизвестные поправки в интервалы не входят.", 18, ink)
    svg.append("</g></svg>\n")
    return "\n".join(svg)
