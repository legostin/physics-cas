"""Two consequences of the same charged spectral sum rule."""

from fractions import Fraction as Q
from math import log10


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Связь заряда с дополнительными измерениями</title>',
        '<desc id="d">Слева нижние оценки числа новых состояний при ограничении обмена через тяжёлые фотоны. Справа нижняя оценка двух положительных вкладов в магнитный момент при повышении границы интегрирования.</desc>',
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

    text(56, 49, "097    /    ЭЛЕКТРОН НА ДЕВЯТИ ОКРУЖНОСТЯХ", 15, teal, 700)
    text(56, 93, "Что меняется при подавлении тяжёлых фотонов?", 32, ink, 700)
    text(
        56,
        128,
        "В минимальной модели профиль заряда ограничивает и прямой обмен, и число лёгких состояний.",
        17,
        grey,
    )
    top = results["joint"]["rows"][0]
    t = top["windows"][4]
    text(56, 188, "Новые заряженные состояния", 22, ink, 700)
    text(56, 218, "Нижняя граница для масс менее 1 МэВ", 16, grey)
    text(56, 248, "Вклад тяжёлых фотонов в прямой обмен", 15, grey)
    for i, (j, s) in enumerate(((0, "0%"), (2, "0,01%"), (3, "1%"), (4, "10%"), (5, "100%"))):
        n = t["charges"][j]["partners"]
        y = 284 + 44 * i
        text(126, y + 6, s, 17, ink, 500, "end")
        rect(148, y - 10, 8.7 * n, 21, teal)
        text(164 + 8.7 * n, y + 6, n, 17, teal, 700)
    path("M578 175V547")
    text(615, 188, "Поправка к магнитному моменту", 22, ink, 700)
    text(615, 218, "Нижняя оценка суммы двух вкладов в aₑ", 16, grey)

    def pos(q):
        return 475 - 34 * (log10(float(q)) + 11)

    for j, s in [(-11, "10⁻¹¹"), (-9, "10⁻⁹"), (-7, "10⁻⁷"), (-5, "10⁻⁵")]:
        y = 475 - 34 * (j + 11)
        path(
            f"M690 {y}H1144",
            red if j == -11 else line,
            1.5,
            'stroke-dasharray="5 4"' if j == -11 else "",
        )
        text(677, y + 5, s, 15, red if j == -11 else grey, 500, "end")
    for i, u in enumerate(top["windows"][1:]):
        x = 717 + 78 * i
        y = pos(Q(u["magnetic"]["lower"]))
        path(f"M{x} 475V{y:.2f}", teal, 4)
        svg.append(f'<circle cx="{x}" cy="{y:.2f}" r="6" fill="{teal}"/>')
        text(x, 501, str(u["edge_ev"] / 1e6).replace(".", ","), 15, grey, 400, "middle")
    text(906, 533, "Верхняя энергия спектрального интеграла, МэВ", 15, grey, 400, "middle")
    text(56, 510, "Проценты даны относительно обычного фотона", 15, grey)
    text(56, 533, "при пространственноподобном импульсе Q = mₑ.", 15, grey)
    path("M56 564H1144")
    count = next(
        x["uniform_states"]
        for x in metadata["uniform"]
        if x["edge_ev"] == 2000000 and x["stiffness"] == 1
    )
    text(56, 602, "Контроль на равномерном профиле", 19, ink, 700)
    text(
        56,
        634,
        f"Тяжёлые фотоны не дают прямого обмена. Явный спектр содержит {count} новых состояния легче 1 МэВ.",
        17,
        ink,
    )
    text(
        56,
        678,
        "Пунктир показывает выбранный допуск. Знак и величина остальных вкладов в aₑ требуют отдельной проверки.",
        16,
        grey,
    )
    return "\n".join(svg + ["</g></svg>", ""])
