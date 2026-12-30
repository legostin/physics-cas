"""A slice through a disconnected minimum and the five radius models."""

from fractions import Fraction as Q
from math import cos, pi


def figure(results, controls):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Как удержать тор радиусов</title>',
        '<desc id="d">В примере четвёртой степени две орбиты с зазором. Шестая степень убирает вторую. Для профилей S, A, B хватило четвёртой степени, для C и D нужна шестая.</desc>',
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

    text(52, 49, "104   /   СТАБИЛИЗАЦИЯ РАДИУСОВ", 16, teal, 700)
    text(52, 100, "Массы не определяют число поверхностей минимумов", 35, ink, 700)
    text(
        52,
        138,
        "Слева меняется фаза одной волны из восьми. Справа показаны пять моделей из поиска по показаниям часов.",
        17,
        grey,
    )
    path("M52 163H1148")
    text(52, 205, "Что пропускает локальный тест", 23, ink, 700)
    text(660, 205, "Минимальная степень потенциала", 23, ink, 700)
    path("M612 189V548")
    x = lambda t: 104 + 465 * t
    y = lambda t: 485 - 336 * t
    for j in range(4):
        yy = y(j / 5)
        text(90, yy + 6, ("0" if j == 0 else f"0,{2 * j}"), 16, grey, 400, "end")
        path(f"M104 {yy}H569", line, 1)
    for j, name in enumerate(("0", "π/2", "π", "3π/2", "2π")):
        text(x(j / 4), 511, name, 17, grey, 400, "middle")
    text(61, 251, "V", 18, ink, 700)
    text(335, 548, "Фаза первой волны", 16, grey, 400, "middle")
    for key, color, x0, label in (
        ("index", red, 139, "Степень 4"),
        ("gap", teal, 354, "Степень 6"),
    ):
        path(f"M{x0} 245h35", color, 4)
        text(x0 + 46, 251, label, 17, color, 700)
        z = results[key]["well"]["binomials"]

        def height(t, z=z):
            return sum(float(Q(a["weight"])) * (1 - cos(2 * pi * t * a["frequency"][0])) for a in z)

        path(
            "M" + "L".join(f"{x(j / 240):.2f} {y(height(j / 240)):.2f}" for j in range(241)),
            color,
            3.5,
        )
        value = controls["probe_before" if key == "index" else "probe_after"]["total"]
        yy = y(float(Q(value)))
        svg.append(f'<circle cx="{x(0.5)}" cy="{yy}" r="6" fill="{color}"/>')
        text(x(0.5), yy - 20, value, 17, color, 700, "middle")
    for x0, label in ((661, "Профиль"), (798, "Степень"), (935, "Моды с массой"), (1100, "Нули")):
        text(x0, 256, label, 16, grey)
    for j, (name, key) in enumerate(
        zip("SABCD", ("single", "duala", "dualb", "square", "double"), strict=True)
    ):
        a = results[key]["forms"][0]
        d = a["classification"]["degree"]
        c = teal if d == 4 else red
        yy = 294 + 43 * j
        path(f"M660 {yy - 26}H1148")
        text(683, yy, name, 19, ink, 700)
        rect(797, yy - 14, 14 * d, 12, c)
        text(897, yy, str(d), 18, c, 700)
        text(995, yy, str(a["well"]["massive"]), 18, ink, 400, "middle")
        text(1121, yy, str(a["well"]["zero"]), 18, ink, 400, "middle")
    path("M660 483H1148")
    a = controls["groups"][0]["orders"]
    text(660, 517, f"Из 64 профилей одной группы для {a['4']} хватает степени 4.", 16, grey)
    text(660, 543, f"Оставшимся {a['6']} нужна степень 6.", 16, grey)
    rect(52, 575, 1096, 106, "#e7f1ef")
    text(76, 614, "Сохраняются 20 перестановок окружностей", 22, teal, 700)
    text(
        76,
        651,
        "При полной взаимозаменяемости внутри блоков у каждой модели возникает ещё как минимум 4 нулевые моды.",
        17,
        ink,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
