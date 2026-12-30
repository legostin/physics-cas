"""Show both the formal mixed threshold and the height just below it."""


def figure(rows, controls):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Совместное действие двух поправок на барьер</title>',
        '<desc id="d">Слева порог слияния в зависимости от доли стенки. Справа доли исходной высоты при 49 процентах двух индивидуальных коэффициентов.</desc>',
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

    def circle(x, y, r, c):
        svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')

    def decimal(x, n):
        return f"{float(x):.{n}f}".replace(".", ",")

    text(50, 48, "107   /   M-ТЕОРИЯ     •     ПОСТОЯННЫЙ ПОТОК", 15, teal, 700)
    text(50, 95, "Две поправки сдвигают порог слияния", 36, ink, 700)
    text(
        50,
        130,
        "За единицу для каждой поправки взят коэффициент, при котором она одна сводит минимум и седло в одну точку.",
        17,
        grey,
    )
    path("M50 157H1150")
    text(50, 197, "Сумма долей при слиянии", 22, ink, 700)
    text(50, 225, "Доля стеночного члена в нормированной смеси меняется от 0 до 1.", 15, grey)
    x0, x1 = 108, 602

    def x(w):
        return x0 + (x1 - x0) * float(w)

    def y(u):
        return 267 + (1 - float(u)) / 0.016 * 212

    for k in range(5):
        h = 1 - 0.004 * k
        row = y(h)
        path(f"M{x0} {row}H{x1}", grey if not k else line)
        text(x0 - 12, row + 5, decimal(h, 3), 14, grey, 400, "end")
        text(x(k / 4), 513, decimal(k / 4, 2), 14, grey, 400, "middle")
    text((x0 + x1) / 2, 546, "Доля стеночного члена", 15, ink, 600, "middle")
    samples = rows["curve"]["curve"]
    points = [(x(p["share"]), y(p["threshold"])) for p in samples]
    path("M" + " L".join(f"{a:.2f} {b:.2f}" for a, b in points), teal, 3)
    for a, b in points:
        circle(a, b, 3.4, teal)
    candidate = rows["curve"]["candidate"]
    cx, cy = x(candidate["share"]), y(candidate["threshold"])
    circle(cx, cy, 7, "#fbfcfa")
    circle(cx, cy, 5.5, red)
    path(f"M{cx} {cy - 11}V397", red, 1.4)
    text(cx, 354, "Минимум в расчёте", 15, grey, 400, "middle")
    text(cx, 384, decimal(candidate["threshold"], 6), 23, red, 700, "middle")
    path("M650 191V551")
    text(693, 197, "Сколько осталось от барьера", 21, ink, 700)
    text(693, 225, "Каждый включённый член взят при 49% своего порога.", 15, grey)
    for i, (item, name) in enumerate(
        zip(
            controls["separate"][:3],
            ("Кривизна в объёме", "Отражение от стенки", "Оба вклада"),
            strict=True,
        )
    ):
        b = 273 + 87 * i
        color = teal if i != 2 else red
        pct = float(item["relative"]) * 100
        text(693, b, name, 17, ink, 600)
        text(1145, b, decimal(pct, 2 if i != 2 else 4) + "%", 19, color, 700, "end")
        rect(693, b + 15, 452, 18, "#e5ecec")
        rect(693, b + 15, 452 * pct / 35, 18, color)
        if i == 2:
            path(f"M693 {b + 10}V{b + 38}", red, 2)
    for i in range(8):
        text(693 + i * 452 / 7, 514, f"{i * 5}%", 13, grey, 400, "middle")
    text(919, 546, "Высота относительно исходной", 15, ink, 600, "middle")
    rect(50, 581, 1100, 99, "#e7f2ef")
    text(73, 618, "Что означает этот масштаб", 18, teal, 700)
    text(
        73,
        649,
        "Отдельные пороги порядка 2,36 × 10³¹ и 36 917. Вблизи порога уже важны повторные рассеяния.",
        17,
        ink,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"
