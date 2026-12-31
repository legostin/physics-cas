"""Analytic bounds and a two-dimensional slice of the cubic certificate."""

from fractions import Fraction as Q

from physics_cas.ceiling_cones import value


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Предел вакуумной энергии в ведущем потенциале</title>',
        '<desc id="d">Границы отношения энергии к модулю вклада Казимира и сечение достаточного условия.</desc>',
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

    text(54, 47, "PHYSICS CAS   /   113     •     ПОЛОЖИТЕЛЬНЫЕ МИНИМУМЫ", 15, teal, 700)
    text(54, 97, "Вакуумная энергия и вклад Казимира", 39, ink, 700)
    text(
        56,
        134,
        "Ведущий потенциал. Семь периодов, три сдвига и амплитуда поля на стенке.",
        20,
        grey,
    )
    path("M54 163 H1146")
    path("M582 195 V579")
    text(55, 211, "Верхние границы V / D", 24, ink, 700)
    text(55, 245, "D — модуль отрицательного вклада.", 17, grey)
    edge = Q(results["edge"]["input"]["factor"])
    for y, k, tag, col in [
        (301, 48, "Формула (3.9) Гюлерюза", grey),
        (410, edge, "Три масштаба и сдвиг решётки", teal),
        (519, 167, "Численный ориентир из переписи", ink),
    ]:
        text(56, y, tag, 17, col, 600)
        text(531, y, f"1 / {float(k):g}".replace(".", ","), 17, col, 600, "end")
        rect(56, y + 19, 398, 15, "#e4ebee")
        rect(56, y + 19, round(398 * 48 / float(k), 3), 15, col)
        text(532, y + 33, f"{100 / float(k):.3f} %".replace(".", ","), 15, col, 600, "end")
    text(629, 211, "Граница метода", 24, ink, 700)
    text(630, 245, "Кубическая форма при H = 1 и P = r = 0.", 17, grey)
    low = Q(521, 1000)

    def x(z):
        return round(684 + 432 * (float(z) - float(low)) / 0.03, 2)

    def y(f):
        return round(477 - 9250 * float(f), 2)

    for i in (0, 5, 10, 15, 20):
        j = y(Q(i, 1000))
        path(f"M684 {j} H1116", grey if not i else line, 1.6 if not i else 1)
        text(671, j + 5, (f"0,{i:03}" if i else "0"), 14, grey, 400, "end")
    for i in (525, 530, 535, 540, 545, 550):
        j = x(Q(i, 1000))
        path(f"M{j} 477 v6", grey)
        text(j, 505, f"0,{i}", 14, grey, 400, "middle")
    text(1138, 504, "z", 16, ink, 700)
    curves = {}
    for key, col, lab in (("edge", teal, "96,53"), ("outside", red, "96,54")):
        p = {tuple(k): Q(v) for v, *k in results[key]["form"]["terms"]}
        curves[key] = p
        points = []
        for i in range(181):
            z = low + Q(i, 6000)
            points.append(f"{x(z)} {y(value(p, (1, 0, z, 0)))}")
        path("M" + " L".join(points), col, 3)
        j = Q(541 if key == "edge" else 546, 1000)
        text(
            x(j) + 4,
            y(value(p, (1, 0, j, 0))) + (-30 if key == "edge" else 18),
            f"n = {lab}",
            14,
            col,
            700,
        )
    h, _, z, _ = results["outside"]["point"]
    u = Q(z, h)
    px = x(u)
    py = y(value(curves["outside"], (1, 0, u, 0)))
    path(f"M{px} {py} v45 l-16 13 H698", red, 1.5)
    svg.append(
        f'<circle cx="{px}" cy="{py}" r="5.5" fill="{red}" stroke="white" stroke-width="1.3"/>'
    )
    text(699, 565, "При z = 7/13 значение отрицательно.", 16, red, 600)
    rect(52, 608, 1096, 77, "#e9f3f1")
    text(
        75,
        639,
        "Проверка 96,53 охватывает всю область. На графике показано одно сечение.",
        18,
        ink,
        600,
    )
    text(
        75,
        667,
        "Для 96,54 отвергнуто только достаточное условие. Существование минимума отсюда не следует.",
        17,
        ink,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"
