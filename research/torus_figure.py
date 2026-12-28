"""Active products, kinetic completion and the two distinct perturbative orders."""

from fractions import Fraction as Q


def figure(results, audit):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Из чего складывается геометрия с двумя лёгкими полями</title>',
        '<desc id="d">Выбранные произведения десяти радиусов дают знаки плюс и минус. Пять дополнительных радиусов восстанавливают кинетическую энергию. Сумма их кубов может менять вакуум.</desc>',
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

    active = results["demo"]
    m = active["kinetic"]
    purple = "#625495"
    text(44, 52, "Как получить два знака связи из одних и тех же радиусов", 30, ink, 700)
    text(
        45,
        89,
        "Десять копий, группа [10, 1, 4]. Полный объём постоянен. Массу каждой копии задаёт своя окружность.",
        18,
        grey,
    )
    path("M45 115H1155")
    text(45, 159, "Какие радиусы входят в произведение", 22, ink, 700)
    text(45, 200, "Номер", 16, grey)
    for i in range(10):
        x = 164 + 47 * i
        text(x, 200, i, 16, grey, 400, "middle")
        for k, (y, col) in zip(("1", "-1"), ((242, teal), (300, purple)), strict=True):
            chosen = i in active["products"]["masks"][k]["subset"]
            svg.append(
                f'<circle cx="{x}" cy="{y}" r="16" fill="none" stroke="{col if chosen else line}" stroke-width="{6 if chosen else 2}"/>'
            )
            if chosen:
                svg.append(f'<circle cx="{x}" cy="{y}" r="4" fill="{col}"/>')
    text(45, 248, "s = +1", 19, teal, 700)
    text(45, 306, "s = −1", 19, purple, 700)
    text(45, 358, "Оба произведения содержат окружность 0.", 17, ink, 600)
    text(45, 387, "При этом условии у каждого знака ровно одно решение.", 16, grey)
    path("M45 413H620")
    text(45, 454, "Ещё пять окружностей задают кинетику", 22, ink, 700)
    text(45, 489, "Доля в кинетическом коэффициенте при λ = 0,005", 16, grey)
    a = Q(m["active"]) / Q(m["target"])
    for y, label, value, c in (
        (540, "Первые десять", a, teal),
        (594, "Дополнительные", 1 - a, ink),
    ):
        text(45, y, label, 19, c, 600)
        text(611, y, f"{float(value) * 100:.6f}%".replace(".", ","), 22, c, 700, "end")
    path("M650 138V618")
    text(680, 159, "Поиск до 24 копий", 22, ink, 700)
    z = audit["through_24"]
    text(
        680,
        195,
        f"Схем всего {z['all']}. В {z['degree_at_least_four']} из них первая гармоника",
        17,
        grey,
    )
    text(680, 220, "суммы возникает в степени 4 или выше.", 17, grey)
    x = 680
    c = z["outcomes"]
    for i, (v, col, title) in enumerate(
        (
            (c["both"], teal, "Оба знака"),
            (c["one"], purple, "Только один"),
            (c["conjugate"] + c["odd"], "#977c68", "Ни одного"),
        )
    ):
        w = round(473 * v / z["degree_at_least_four"])
        rect(x, 250, w, 18, col)
        x += w
        rect(680, 291 + 36 * i, 13, 13, col)
        text(708, 303 + 36 * i, title, 17, grey)
        text(1153, 303 + 36 * i, v, 18, ink, 700, "end")
    path("M680 413H1155")
    text(680, 454, "Цена минимальной геометрии", 22, ink, 700)
    for y, title, t, c in (
        (510, "Пять добавочных радиусов", "λ³", red),
        (555, "Десять исходных радиусов", "λ⁸", teal),
    ):
        text(682, y, t, 29, c, 700)
        text(751, y - 2, title, 17, ink, 600)
    text(680, 599, "Порядки первых возможных угловых поправок", 16, grey)
    text(680, 622, "в симметричных суммах степеней логарифмов.", 16, grey)
    path("M45 652H1155")
    text(
        45,
        691,
        "Геометрия воспроизводит заданные отклики. Устойчивость по остальным направлениям остаётся открытой.",
        17,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
