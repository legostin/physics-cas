"""Sensitivity of the energy floor to measurement tolerance and mass hierarchy."""

from fractions import Fraction as Q
from math import log2

from .budget_inputs import RESPONSE, UNIT


def figure(meta):
    ink, quiet, green, rust, blue, grid = (
        "#142f48",
        "#496375",
        "#06745e",
        "#ba492c",
        "#4067a5",
        "#d0dedc",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="608" viewBox="0 0 1160 608" role="img" aria-labelledby="title desc">',
        '<title id="title">Минимальная энергия для объяснения разброса частот</title>',
        '<desc id="desc">Слева чувствительность к допуску и числу потерянных измерений. Справа влияние иерархии масс в смешанном отклике.</desc>',
        '<rect width="1160" height="608" fill="#f8f9f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def text(x, y, title, size=15, color=ink, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{title}</text>'
        )

    def line(x, y, u, v, c=grid, w=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{c}" stroke-width="{w}"/>')

    def path(points, color, dots=False):
        xy = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(
            f'<polyline points="{xy}" stroke="{color}" fill="none" stroke-linejoin="round" stroke-width="3"/>'
        )
        if dots:
            for x, y in points:
                svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="3.2" fill="{color}"/>')

    text(36, 35, "073    /    ОПТИЧЕСКИЕ ЧАСЫ    •    Yb⁺ / Sr", 16, green, 700)
    text(35, 80, "Какой запас энергии потребовался бы полю?", 31, ink, 700)
    text(
        36,
        112,
        "Нижняя граница доли от локальной плотности 0,4 ГэВ/см³. Наклон и сдвиг часов свободны.",
        17,
        quiet,
    )
    line(585, 145, 585, 507)
    text(36, 166, "Если моды дают отдельные вклады", 21, ink, 700)
    text(617, 166, "Если отклик содержит произведение полей", 21, ink, 700)
    text(36, 193, "Отклик до 4. Потеря любых измерений", 15, quiet)
    text(617, 193, "Удвоенные допуски, все 94 измерения", 15, quiet)
    for x, c, label in [
        (37, green, "Без потерь"),
        (218, blue, "Одно"),
        (348, rust, "Два"),
        (619, green, "Отклик до 4"),
        (825, rust, "Только произведение"),
    ]:
        line(x, 221, x + 25, 221, c, 3)
        text(x + 32, 226, label, 15, c, 600)
    bottom = 459
    for x in (88, 674):
        for z in range(0, 21, 5):
            y = bottom - z * 9
            line(x, y, x + 443, y)
            text(x - 12, y + 5, str(z) + "%", 13, quiet, 400, "end")
    for j in range(6):
        text(
            88 + j * 443 / 5, 483, f"{1.7 + j / 10:.1f}".replace(".", ","), 14, quiet, 400, "middle"
        )
    for j in range(7):
        text(674 + j * 443 / 6, 483, str(2**j), 14, quiet, 400, "middle")
    line(88 + 443 * 0.6, 253, 88 + 443 * 0.6, bottom, grid)
    for j, c in enumerate((green, blue, rust)):
        pts = [
            (88 + (float(Q(k)) - 1.7) * 886, bottom - 900 * float(Q(v[j]) / (4 * UNIT * RESPONSE)))
            for k, *v in meta["scan"]
        ]
        path(pts, c, True)
    b = Q(meta["cases"]["standard"]["levels"][0]["lower"]) / (UNIT * RESPONSE)
    text(367, 409, f"{float(25 * b):.2f}%".replace(".", ","), 15, green, 700)
    for norm, c in [(1, rust), (4, green)]:
        pts = []
        for i in range(181):
            r = 2 ** (i / 30)
            pts.append((674 + 443 * i / 180, bottom - 900 * float(b / norm) * 2 / (r + 1 / r)))
        path(pts, c)
        z = float(b / norm) * 100
        at = 674 + 443 * log2(z + (z * z - 1) ** 0.5) / 6
        label = 381 if norm == 4 else 410
        line(at, label + 5, at, 450, c)
        text(at, label, f"{z + (z * z - 1) ** 0.5:.3f}".replace(".", ","), 14, c, 600, "middle")
    line(674, 450, 1117, 450, ink)
    text(662, 453, "1%", 13, ink, 600, "end")
    text(310, 512, "Множитель опубликованных ошибок", 15, ink, 600, "middle")
    text(895, 512, "Отношение большей массы к меньшей", 15, ink, 600, "middle")
    line(36, 537, 1124, 537)
    text(
        36,
        565,
        "При допуске 2 потеря одного измерения снимает нижнюю границу. При 1,8 она сохраняется даже после двух потерь.",
        15,
        ink,
        600,
    )
    text(
        36,
        588,
        "Это условие для объяснения всего разброса в заданных пределах. Данные сами по себе не устанавливают наличие поля.",
        15,
        quiet,
    )
    return "\n".join([*svg, "</g></svg>", ""])
