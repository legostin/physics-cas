"""Read the sign at fixed volume and compare two starting shapes."""

from fractions import Fraction as Q
from math import sqrt

from physics_cas.facet_windows import slice_cost, slice_value


def figure(rows, controls):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Одна скорость сжатия, две разные судьбы энергии</title>',
        '<desc id="d">Отношение квадрата радиусов от 1,0622 до 4,2863 даёт отрицательный главный коэффициент. Показаны два набора радиусов при единичном объёме.</desc>',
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

    text(50, 49, "106   /   ТЕСТ УСТОЙЧИВОСТИ ПРИ ПОСТОЯННОМ ОБЪЁМЕ", 16, teal, 700)
    text(50, 98, "Одна скорость сжатия, два разных исхода", 38, ink, 700)
    text(
        50,
        135,
        "Первые три радиуса уменьшаются с одинаковой относительной скоростью. Четвёртый растёт, сохраняя объём.",
        17,
        grey,
    )
    path("M50 162H1150")
    path("M675 185V552")
    text(50, 201, "Множитель, нужный для компенсации", 21, ink, 700)
    text(50, 230, "Квадраты начальных радиусов равны 1, q, q и 1/q².", 16, grey)
    data = rows["window"]
    prices = list(map(Q, data["prices"][:3]))
    x = lambda q: 116 + (float(q) - 1) * 116
    y = lambda m: 455 - (float(m) - 1) * 4200
    q0 = [sum(Q(x["q"]) for x in data["crossings"][k]) / 2 for k in ("lower", "upper")]
    rect(x(q0[0]), 257, x(q0[1]) - x(q0[0]), 250, "#fbece5")
    for m in (99, 100, 101, 102, 103, 104):
        yy = y(Q(m, 100))
        text(101, yy + 5, ("%.2f" % (m / 100)).replace(".", ","), 15, grey, 400, "end")
        path(
            f"M116 {yy:.2f}H638",
            ink if m == 100 else line,
            1.5 if m == 100 else 1,
            'stroke-dasharray="6 4"' if m == 100 else "",
        )
    for i in range(1, 6):
        text(x(i), 528, str(i), 15, grey, 400, "middle")
    text(373, 557, "Отношение квадратов радиусов q", 16, grey, 400, "middle")
    points = []
    for i in range(181):
        q = Q(40 + i, 40)
        v = slice_value(1, 3, 8, 192, q)
        c = slice_cost(prices, 8, q)
        points.append((x(q), y((v.lo + v.hi) / (c.lo + c.hi))))
    path("M" + "L".join(f"{a:.2f} {b:.2f}" for a, b in points), ink, 3.1)

    def dot(a, b, c):
        svg.append(
            f'<circle cx="{a:.2f}" cy="{b:.2f}" r="5.5" fill="{c}" stroke="white" stroke-width="1.5"/>'
        )

    for q in q0:
        dot(x(q), y(1), red)
    dot(x(1), y(Q(controls["values"]["blind"]["ratio"])), teal)
    dot(x(2), y(Q(controls["values"]["simple"]["ratio"])), red)
    dot(x(Q(controls["example"]["q"])), y(Q(controls["example"]["scale"])), ink)
    text(217, 291, "1,0359202", 16, ink, 700)
    rect(311, 294, 179, 62, "#fbece5")
    text(400, 314, "Энергия уходит вниз", 16, red, 700, "middle")
    text(400, 341, "при множителе 1", 16, red, 500, "middle")
    text(702, 201, "Два пути при множителе 1", 21, ink, 700)
    text(702, 230, "Начальные радиусы и предел энергии", 16, grey)
    for k, (name, color, values, labels) in enumerate(
        (
            ("Равные радиусы", teal, [1, 1, 1, 1], ["1"] * 4),
            ("Смещённый старт", red, [1, sqrt(2), sqrt(2), 0.5], ["1", "√2", "√2", "½"]),
        )
    ):
        yy = 263 + 159 * k
        text(702, yy, name, 17, ink, 700)
        for i, (r, v) in enumerate(zip(values, labels, strict=True)):
            cx = 733 + 79 * i
            svg.append(
                f'<circle cx="{cx}" cy="{yy + 55}" r="{24 * r:.3f}" stroke="{color}" fill="{color}" fill-opacity=".08" stroke-width="2.5"/>'
            )
            text(cx, yy + 61, v, 16, color, 700, "middle")
        text(1067, yy + 66, "+∞" if not k else "−∞", 35, color, 700)
        key = "simple" if k else "blind"
        row = rows[key]["face"]
        coeff = float(Q(row["price"][0]) - Q(controls["values"][key]["energy"]))
        z = f"{coeff:+.5f}".replace(".", ",").replace("-", "−")
        text(702, yy + 117, "Ведущий коэффициент", 16, grey)
        text(970, yy + 117, z, 19, color, 700)
    path("M702 399H1150")
    rect(50, 582, 1100, 99, "#e7f1ef")
    text(73, 620, "Все прямые из точки равных радиусов дают рост энергии.", 21, teal, 700)
    text(
        73,
        656,
        "При другом начальном соотношении радиусов та же скорость сжатия ведёт к сколь угодно отрицательной энергии.",
        16,
        ink,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
