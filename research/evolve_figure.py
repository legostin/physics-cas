"""Two predictions at the same epochs. All values come from the checked report."""

from fractions import Fraction as Q


def figure(z):
    dates = z["calendar"]["dates"]
    plan = z["calendar"]["plan"]
    forces = z["gravity"]["trials"]
    ink = "#142f42"
    grey = "#516774"
    blue = "#245998"
    green = "#007965"
    red = "#a84121"
    rule = "#c9d6dc"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 720" width="1200" height="720" role="img" aria-labelledby="title desc">',
        '<title id="title">Как отличить модели с общим источником двух масс</title>',
        '<desc id="desc">Вычисленные интервалы контраста трёх измерений часов для двух групп и прямой. Справа приведён прогноз разности ускорений за те же трое суток. Наблюдений здесь нет.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, label, size=17, col=ink, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" font-weight="{weight}" text-anchor="{anchor}">{label}</text>'
        )

    def path(x, y, a, b, color=rule, width=1):
        svg.append(
            f'<path d="M{x} {y}L{a} {b}" fill="none" stroke="{color}" stroke-width="{width}"/>'
        )

    def dot(x, y, color):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="5" stroke="white" stroke-width="2" fill="{color}"/>'
        )

    def fp(x, n=2):
        return f"{float(Q(x)):.{n}f}".replace(".", ",").replace("-", "−")

    text(
        48, 46, "PHYSICS CAS    /    084   ·   ПРОГНОЗ ДЛЯ ФИКСИРОВАННЫХ ТРАЕКТОРИЙ", 15, green, 700
    )
    text(48, 100, "Два способа проверить одну модель", 36, ink, 700)
    text(
        48,
        137,
        "Три измерения в 2027 году с интервалом 32 суток. Результаты рассчитаны до получения данных.",
        19,
        grey,
    )
    path(48, 166, 1152, 166)
    text(48, 208, "Часы  ·  Yb⁺ E3 / Sr", 24, ink, 700)
    text(48, 241, "Второе показание минус полусумма первого и третьего", 16, grey)
    text(48, 264, "в абсолютных единицах 10⁻¹⁸", 16, grey)
    path(681, 183, 681, 553)

    def xcoord(x):
        return round(201 + (float(Q(x)) + 8.5) * 44)

    for u in range(-8, 2, 2):
        x = xcoord(u)
        path(x, 283, x, 452)
        text(x, 477, str(u).replace("-", "−"), 15, grey, 400, "middle")
    labels = [
        ("large", "200 МэВ, 20 ГэВ", blue),
        ("light", "7 МэВ", green),
        ("affine", "Прямая", grey),
    ]
    for i, (k, name, col) in enumerate(labels):
        l, h = map(Q, plan["intervals"][plan["families"].index(k)])
        y = 310 + 59 * i
        text(48, y + 6, name, 16, col, 700)
        x1, x2 = xcoord(l - 1), xcoord(h + 1)
        svg.append(
            f'<rect x="{x1}" y="{y - 10}" width="{x2 - x1}" height="20" rx="3" fill="{col}" opacity="0.19"/>'
        )
        path(x1, y - 9, x1, y + 9, col, 2)
        path(x2, y - 9, x2, y + 9, col, 2)
        path(xcoord(l) - 1, y, xcoord(h) + 1, y, col, 20)
        val = "0" if not l else f"{fp(l)} … {fp(h)}"
        text(x2 + 12 if i != 2 else x1 - 12, y + 5, val, 15, col, 600, "start" if i != 2 else "end")
    text(48, 514, "Яркая метка — прогноз. Полоса включает ошибку ±0,50", 16, grey)
    text(48, 537, "у каждого из трёх показаний. Линейный дрейф сокращается.", 16, grey)
    text(711, 208, "Свободное падение", 24, ink, 700)
    text(711, 241, "Пара TA6V и PtRh в поле Земли", 16, grey)
    text(711, 264, "Параметр Этвёша η в единицах 10⁻¹⁸", 16, grey)
    for i, label in enumerate(["23 окт.", "24 ноя.", "26 дек."]):
        text(861 + 108 * i, 310, label, 16, grey, 600, "middle")
    for j, (k, name, col) in enumerate(
        [
            ("low", "7 МэВ", green),
            ("base", "200 МэВ", blue),
            ("high", "20 ГэВ", blue),
            ("flip", "D = +5", red),
        ]
    ):
        y = 338 + j * 40
        path(711, y - 18, 1151, y - 18)
        dot(717, y + 1, col)
        text(731, y + 6, name, 16, col, 700)
        for i, (l, h) in enumerate(forces[k]["dates"]):
            text(861 + 108 * i, y + 6, fp((Q(l) + Q(h)) / 2, 3), 17, ink, 500, "middle")
    text(711, 514, "Даны середины расчётных интервалов.", 16, grey)
    text(711, 537, "В последней строке взят другой знак связи при 200 МэВ.", 15, grey)
    svg.append('<rect x="48" y="573" width="1104" height="109" rx="6" fill="#e5efec"/>')
    text(68, 609, "  ·  ".join(".".join(d.split("-")[::-1]) for d in dates), 21, ink, 700)
    text(
        1130,
        609,
        f"{plan['candidates']:,} вариантов расписания".replace(",", " "),
        17,
        green,
        700,
        "end",
    )
    text(
        68,
        641,
        f"Зазор между прогнозами часов до ошибок прибора составляет {fp(plan['gap'], 3)} × 10⁻¹⁸.",
        17,
    )
    text(
        68,
        665,
        "Для каждого окна задан центр в полдень UTC и длительность до суток. Другие траектории могут дать иной результат.",
        15,
        grey,
    )
    return "\n".join(svg + ["</g></svg>", ""])
