"""First unavoidable power of the wrapped angular potential."""

from fractions import Fraction as Q
from math import floor


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Какую часть угловой зависимости нельзя убрать?</title>',
        '<desc id="d">Сравнение трёх способов выбрать поля на шести и девяти окружностях. Первый неизбежный порядок возрастает с пяти до восьми при добавлении свободы подстройки.</desc>',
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

    text(56, 48, "099    /    ВАКУУМНАЯ ЭНЕРГИЯ НА ПОДТОРАХ", 15, teal, 700)
    text(56, 94, "Что остаётся после подстройки объёмных членов?", 32, ink, 700)
    text(
        56,
        130,
        "Первый неизбежный порядок по t = λ² / 4 для периодических безмассовых полей. Нормируем на max |g| = 1.",
        17,
        grey,
    )

    text(56, 190, "Свобода выбора", 19, ink, 700)
    text(581, 190, "Степень t", 17, grey, 600, "middle")
    text(882, 190, "Хотя бы одна гармоника", 17, grey, 600)

    def at(n):
        return 397 + 92 * (n - 4)

    for n in range(4, 9):
        x = at(n)
        text(x, 224, str(n), 17, grey, 600, "middle")
        path(f"M{x} 238 V445", line)
    powers = {5: "⁵", 7: "⁷", 8: "⁸"}
    for j, (k, label, sub) in enumerate(
        [
            ("maskscan0", "9 окружностей", "Один объёмный член"),
            ("same", "6 и 9, веса одного знака", "Два объёмных члена"),
            ("demo", "6 и 9, любые знаки", "Два объёмных члена"),
        ]
    ):
        y = 265 + j * 76
        col = red if j == 2 else teal
        w = results[k]["search"]["witness"]
        n = w["order"]
        text(56, y - 4, label, 19, ink, 600)
        text(56, y + 21, sub, 16, grey)
        path(f"M{at(4)} {y} H{at(n)}", col, 2)
        for m in range(4, n):
            svg.append(
                f'<circle cx="{at(m)}" cy="{y}" r="7" fill="#fbfcfa" stroke="{col}" stroke-width="2"/>'
            )
        svg.append(f'<circle cx="{at(n)}" cy="{y}" r="18" fill="{col}"/>')
        text(at(n), y + 6, str(n), 18, "white", 700, "middle")
        v = str(floor(1000 * Q(w["lower"])) / 1000).replace(".", ",")
        text(882, y + 9, "≥ " + v + " t" + powers[n], 27, col, 700)
    path("M56 474 H1144")
    text(56, 514, "Почему седьмого порядка иногда мало", 22, ink, 700)
    text(
        56,
        549,
        "На пятом порядке три гармоники связаны в отношении 1 ∶ 10 ∶ 5. На седьмом остаётся одно условие,",
        17,
        grey,
    )
    text(
        56,
        577,
        "которое можно выполнить противоположными весами. На восьмом возникает второе, независимое.",
        17,
        grey,
    )
    rect(56, 612, 1088, 71, "#e6f2ed")
    count = len(metadata["integral"]["values"])
    text(
        76,
        642,
        f"Для λ = 0,005 последняя нижняя граница равна примерно 3,57 × 10⁻⁴¹. Все {count} коэффициентов",
        17,
        teal,
        600,
    )
    text(
        76,
        668,
        "проверены прямым интегрированием. Само наличие остатка ещё не говорит о его наблюдаемости.",
        17,
        teal,
        600,
    )
    return "\n".join([*svg, "</g></svg>", ""])
