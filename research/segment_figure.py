"""The overlap of attained triples, and ways to recover separation."""

from fractions import Fraction as Q
from math import ceil, floor


def figure(z):
    plans = z["plans"]
    ink, grey, blue, green, rust, light = (
        "#183146",
        "#4e6271",
        "#235f9c",
        "#057464",
        "#a34828",
        "#cdd7de",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Проверка прогноза при неизвестной начальной скорости</title>',
        '<desc id="d">У двух семейств совпадает целый интервал контрастов трёх измерений. Четыре выбранных измерения дают разделение. При смене знака связи меняется знак контраста свободного падения.</desc>',
        '<rect width="1200" height="720" fill="#fcfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, color=ink, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, r, t, color=light, sw=1):
        svg.append(f'<path d="M{x} {y}L{r} {t}" fill="none" stroke="{color}" stroke-width="{sw}"/>')

    def number(q, n):
        return f"{float(Q(q)):.{n}f}".replace("-", "−").replace(".", ",")

    def chart(x1, x2, y1, ticks, rows, places):
        def pos(u):
            return round(x1 + (x2 - x1) * float((Q(u) - ticks[0]) / (ticks[-1] - ticks[0])))

        for t in ticks:
            x = pos(t)
            line(x, y1 - 22, x, y1 + 73, grey if t == 0 else light)
            text(x, y1 + 97, number(t, places), 14, grey, 400, "middle")
        for i, (label, data, col) in enumerate(rows):
            y = y1 + i * 47
            a, b = map(pos, data)
            text(x1 - 16, y + 5, label, 16, col, 700, "end")
            line(a, y, b, y, col, 12)
            for x in (a, b):
                line(x, y - 10, x, y + 10, col, 2)

    text(48, 46, "PHYSICS CAS   /   085     ·     ПРОВЕРКА ПРОГНОЗА", 15, green, 700)
    text(48, 97, "Когда три измерения дают один и тот же ответ", 34, ink, 700)
    text(
        48,
        133,
        "Меняем только начальную скорость медленного поля. Весь проверенный диапазон проходит три ряда часов.",
        18,
        grey,
    )
    line(48, 161, 1152, 161)
    text(48, 205, "Прежние три даты", 23, ink, 700)
    text(48, 234, "Достижимые контрасты E3/Sr, 10⁻¹⁸", 16, grey)
    text(655, 205, "Новые четыре даты", 23, ink, 700)
    text(655, 234, "Взвешенная сумма E3/Sr, 10⁻¹⁸", 16, grey)
    line(606, 181, 606, 452)
    old = plans["first"]["triple"]["clock"]
    new = plans["year"]
    rows = [("7 МэВ", "light", green), ("200 МэВ", "main", blue)]
    chart(
        170,
        551,
        287,
        list(range(-8, -2)),
        [(name, old["families"][k]["guaranteed"], c) for name, k, c in rows],
        0,
    )
    chart(
        778,
        1132,
        287,
        [Q(i, 100) for i in range(65, 70 + 1)],
        [(name, new["intervals"][k], c) for name, k, c in rows],
        2,
    )
    a, b = old["common"]
    text(
        48,
        420,
        f"Достижимы все значения от {number(Q(ceil(Q(a) * 100), 100), 2)} до {number(Q(floor(Q(b) * 100), 100), 2)}",
        18,
        rust,
        700,
    )
    text(48, 446, "Совпадение возможно даже без шума прибора.", 16, grey)
    text(
        655,
        420,
        f"Зазор {number(2 * Q(new['bounds'][0]), 4)} до учёта ошибки прибора",
        18,
        green,
        700,
    )
    dates = [".".join(v["date"].split("-")[:0:-1]) for v in new["observations"]]
    text(655, 446, "   ·   ".join(dates) + "    /    2027", 16, grey, 600)
    line(48, 475, 1152, 475)
    text(48, 516, "Отдельный тест знака связи", 23, ink, 700)
    text(48, 548, "Свободное падение TA6V и PtRh при 200 МэВ.", 17, grey)
    text(48, 577, "Контраст η на тех же трёх датах, 10⁻¹⁸.", 17, grey)
    text(48, 610, "23 октября   ·   24 ноября   ·   26 декабря 2027", 16, grey, 600)
    g = plans["sign"]["triple"]["fall"]["families"]
    chart(
        778,
        1132,
        536,
        [Q(i, 100) for i in range(-3, 3)],
        [("D = −5", g["main"]["range"], blue), ("D = +5", g["mirror"]["range"], rust)],
        2,
    )
    svg.append('<rect x="48" y="652" width="1104" height="46" rx="5" fill="#e9f0ee"/>')
    text(
        64,
        681,
        "Расчёт внутри модели. Требуемая чувствительность свободного падения выше достигнутой в использованном опыте.",
        16,
        ink,
        500,
    )
    return "\n".join(svg + ["</g></svg>", ""])
