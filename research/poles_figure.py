"""Bracket and sensitivity of the on-shell partial-wave diagnostic."""


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Вклад резонансов в рассеяние векторных мод</title>',
        '<desc id="d">На общей шкале энергии показаны верхняя оценка до предела и первый пример превышения с точным подсчётом мод. Ниже показана чувствительность к ширине полюсов.</desc>',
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

    text(56, 48, "096    /    ГРАВИТАЦИЯ И КАЛИБРОВОЧНЫЕ ПОЛЯ", 15, teal, 700)
    text(56, 93, "Когда сумма резонансов превышает предел?", 33, ink, 700)
    text(
        56,
        128,
        "Верхний край окна в МэВ. Считаем поперечные гравитоны и пары векторных мод на девяти окружностях.",
        17,
        grey,
    )

    def pos(E):
        return 240 + 10 * (E - 40)

    def start(key, i):
        return metadata["first_ev"][key][i][0] // 10**6

    for e in range(40, 131, 10):
        x = pos(e)
        path(f"M{x} 185V355")
        text(x, 175, e, 16, grey, 500, "middle")
    for i, r in enumerate(results["weighted"]["rows"]):
        y = 230 + 82 * i
        a = r["continuous"]["energy_ev"] // 10**6
        b = start("weighted", i)
        text(56, y + 6, f"n = {r['dimension']}", 22, ink, 700)
        path(f"M240 {y}H1140", line, 2)
        rect(240, y - 7, pos(a) - 240, 14, teal)
        path(f"M{pos(a)} {y}H{pos(b)}", grey, 2, 'stroke-dasharray="5 5"')
        svg.append(f'<circle cx="{pos(b)}" cy="{y}" r="9" fill="{red}"/>')
        text(pos(a), y - 20, a, 21, teal, 700, "middle")
        text(pos(b), y - 20, b, 21, red, 700, "middle")
    rect(57, 376, 35, 11, teal)
    text(108, 388, "До этого края вклад ≤ 1", 16, ink)
    path("M375 382H413", grey, 2, 'stroke-dasharray="5 5"')
    text(427, 388, "Неопределённость", 16, ink)
    svg.append(f'<circle cx="678" cy="382" r="7" fill="{red}"/>')
    text(698, 388, "Первое окно с доказанным превышением", 16, ink)
    path("M56 416H1144")
    text(56, 454, "Проверка устойчивости", 22, ink, 700)
    text(56, 482, "Верхний край первого найденного окна, МэВ", 16, grey)
    for i in (0, 1):
        text(551 + i * 98, 481, f"n = {19 + i}", 16, grey, 600, "end")
    for j, (key, label) in enumerate(
        (
            ("weighted", "Бесконечно узкие полюса"),
            ("narrow", "Ширина до 1% массы"),
            ("broad", "Ширина до 100% массы"),
            ("zero", "Только нулевая мода, оценка по объёму"),
        )
    ):
        y = 516 + 33 * j
        text(56, y, label, 16, ink)
        for i in (0, 1):
            text(551 + i * 98, y, start(key, i), 17, red if j < 3 else grey, 600, "end")
    path("M691 464V629")
    text(731, 486, "Что проверено", 19, ink, 700)
    for j, s in enumerate(
        (
            "Усреднение по квадрату энергии.",
            "Нижний край не выше 97% верхнего.",
            "Верхняя оценка только при нулевой",
            "ширине. Взаимное смешивание",
            "резонансов не учтено.",
        )
    ):
        text(731, 516 + j * 25, s, 16, grey)
    path("M56 647H1144")
    text(
        56,
        682,
        "Условная проверка приближения. Физическая энергия перехода к новой теории неизвестна.",
        17,
        ink,
        600,
    )
    return "\n".join(svg + ["</g></svg>", ""])
