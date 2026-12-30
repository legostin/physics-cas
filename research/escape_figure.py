"""The critical growing cost and the difference between axial and joint deformation."""

from fractions import Fraction as Q


def figure(results, controls):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Сколько окружностей нужно сжать вместе?</title>',
        '<desc id="d">Слева цена одновременного сжатия. Справа наименьший показатель у осевого и совместного сжатия.</desc>',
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

    text(50, 49, "105   /   ЭНЕРГИЯ КАЗИМИРА ПРИ ПОСТОЯННОМ ОБЪЁМЕ", 16, teal, 700)
    text(50, 99, "Когда сжатие одной окружности скрывает неустойчивость", 34, ink, 700)
    text(
        50,
        135,
        "Бозонная башня даёт отрицательную энергию. Коэффициенты указаны после деления на общий масштаб.",
        17,
        grey,
    )
    path("M50 160H1150")
    path("M639 185V560")
    text(50, 201, "Совместное сжатие", 22, ink, 700)
    text(50, 230, "Коэффициент, необходимый на выбранном луче", 16, grey)
    text(681, 201, "Наихудшее направление", 22, ink, 700)
    text(681, 230, "Показатель экспоненты для четырёх радиусов", 16, grey)
    x = lambda d: 127 + (d - 1) * 25.6
    y = lambda a: 495 - 13700 * (float(a) - 2)
    for j in (0, 5, 10, 15):
        yy = y(2 + j / 1000)
        text(111, yy + 5, f"2,{j:03d}", 15, grey, 400, "end")
        path(f"M127 {yy}H590", line, 1)
    for d in (1, 5, 10, 15, 19):
        text(x(d), 519, str(d), 15, grey, 400, "middle")
    text(352, 552, "Число сжимающихся окружностей", 16, grey, 400, "middle")
    for i, (key, c) in enumerate((("nineteen", red), ("demo", teal))):
        v = results[key]
        points = [(x(t["d"]), y(Q(t["per_axis"][0]))) for t in v["faces"][:-1]]
        path("M" + "L".join(f"{a:.2f} {b:.2f}" for a, b in points), c, 2.9)
        for a, b in points:
            svg.append(f'<circle cx="{a:.2f}" cy="{b:.2f}" r="3.8" fill="{c}"/>')
        path(f"M{127 + i * 128} 262h31", c, 3)
        text(168 + i * 128, 267, "n = " + str(v["n"]), 16, c, 700)
    path(f"M127 {y(2.01)}H590", ink, 1.6, 'stroke-dasharray="7 5"')
    text(135, y(2.01) - 12, "Добавка 2,01", 16, ink, 700)
    text(531, 305, "2,01361", 15, red, 700, "end")
    a = x(15)
    b = y(Q(results["nineteen"]["faces"][14]["per_axis"][0]))
    svg.append(
        f'<circle cx="{a}" cy="{b:.2f}" r="8.5" fill="none" stroke="{red}" stroke-width="2"/>'
    )
    path(f"M{a:.2f} {b + 9:.2f}V497", red, 1.4, 'stroke-dasharray="3 5"')
    for j, (title, color) in enumerate((("Только по осям", "#96a9b7"), ("Все направления", teal))):
        rect(682 + j * 227, 252, 22, 12, color)
        text(713 + j * 227, 264, title, 15, grey, 400)
    for j, (title, key) in enumerate(
        (
            ("Две отдельные пары", "group"),
            ("Разные показатели", "corners"),
            ("После усиления", "reweighted"),
        )
    ):
        yy = 301 + j * 83
        text(682, yy, title, 16, ink, 600)
        axis = float(Q(controls["axis_rates"][key]))
        full = float(Q(results[key]["rate"]))
        for k, (q, c) in enumerate(((axis, "#96a9b7"), (full, teal if full > 8 else red))):
            v = yy + 9 + k * 19
            rect(682, v, max(2, 33 * q), 13, c)
            text(
                max(956 if 7 < q < 8 else 0, 693 + 33 * q),
                v + 12,
                (f"{q:.2f}").rstrip("0").rstrip(".").replace(".", ","),
                15,
                c if k else grey,
                700,
            )
    path("M946 281V520", ink, 1.7, 'stroke-dasharray="4 4"')
    text(946, 548, "Критический показатель 8", 16, ink, 600, "middle")
    rect(50, 580, 1100, 100, "#e7f1ef")
    text(73, 619, "Для n = 19 неустойчивость видна при сжатии 15 окружностей", 21, teal, 700)
    text(
        73,
        654,
        "При n = 20 коэффициент 2,01 достаточен на всех направлениях. Этот вывод опирается на теорему о полной сумме.",
        16,
        ink,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
