"""Guaranteed and attainable energy fractions for the photon response."""

from fractions import Fraction as Q
from math import ceil

from .opacity_inputs import exports


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Поляризация фотона и гравитационная шкала</title>',
        '<desc id="d">Энергии, к которым одна из двух поправок превышает единицу. Для шести и девяти общих направлений даны гарантированные верхние границы. Отдельно отмечены два явных спектра.</desc>',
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

    gold = "#9a5a03"
    text(56, 49, "098    /    ФОТОН И МНОГОМЕРНАЯ ГРАВИТАЦИЯ", 15, teal, 700)
    text(56, 94, "На какой энергии одна из двух поправок станет большой?", 31, ink, 700)
    text(
        56,
        129,
        "Проверяем прямой обмен и поляризацию фотона. Энергия указана в долях гравитационной шкалы.",
        17,
        grey,
    )

    text(56, 190, "Граница для произвольного профиля", 21, ink, 700)
    text(56, 222, "Число общих направлений", 15, grey)
    for x, s, c in [(301, "9", teal), (382, "6", gold)]:
        rect(x, 208, 16, 16, c)
        text(x + 24, 222, s, 16, c, 700)

    def xpos(t):
        return 140 + 480 * (t - 0.6) / 0.25

    path(f"M{xpos(0.8)} 257V499", red, 1.6, 'stroke-dasharray="5 4"')
    for j in range(5):
        x = xpos(0.6 + 0.05 * j)
        path(f"M{x} 262V498", line if j != 4 else "none")
        text(x, 519, str(60 + 5 * j) + "%", 14, grey, 400, "middle")
    for j, n in enumerate((15, 18, 19, 20)):
        y = 288 + j * 59
        text(66, y + 6, f"{n}", 18, ink, 700)
        for d, c, shift in [(9, teal, -11), (6, gold, 11)]:
            p = max(
                Q(results[k]["rows"][j]["search"]["fraction"])
                for k in exports()
                if results[k]["wrapped"] == d
            )
            x = xpos(float(p))
            py = y + shift
            label = f"{ceil(p * 1000) / 10:.1f}%".replace(".", ",")
            path(f"M140 {py} H{x:.2f}", c, 4)
            svg.append(f'<circle cx="{x:.2f}" cy="{py}" r="5" fill="{c}"/>')
            text(round(x) + 12, py + 5, label, 15, c, 700)
    text(56, 552, "Строки соответствуют числу дополнительных измерений.", 15, grey)
    path("M631 172V565")
    text(669, 190, "Один и тот же равномерный профиль", 21, ink, 700)
    text(669, 222, "Шесть направлений, обратный радиус 2,3 ГэВ", 16, grey)
    text(669, 253, "Меняем коэффициент внутреннего движения b.", 16, grey)

    def scale(t):
        return 712 + 350 * t

    path(f"M{scale(1)} 272V475", red, 1.8, 'stroke-dasharray="5 4"')
    for i, (k, b, c) in enumerate([("normal", 1, teal), ("rigid", 4, gold)]):
        v = metadata["uniform"][k]
        x = scale(float(v["crossing"]))
        level = f"{float(v['loop_at_gravity']):.2f}".replace(".", ",")
        y = 313 + 107 * i
        text(669, y + 6, f"b={b}", 15, ink, 700)
        rect(712, y - 10, round(x - 712), 20, c)
        label = f"{float(v['crossing']) * 100:.2f}%".replace(".", ",")
        text(round(x) - 8, y + 5, label, 15, "#ffffff", 700, "end")
        text(712, y + 39, "На гравитационной шкале поправка ≈ " + level, 15, grey)
    text(1062, 493, "100%", 15, red, 700, "middle")
    text(669, 525, "Массивные векторы не участвуют в прямом обмене.", 15, grey)
    text(669, 550, "Полосы показывают порог поляризации.", 15, grey)
    path("M56 583H1144")
    text(
        56,
        624,
        "Для границ слева нужны единая метрика и гравитационная шкала не ниже трёх масс электрона.",
        17,
        ink,
        600,
    )
    text(
        56, 662, "Примеры справа проверяют влияние кинетики. Продолжение за 100% условно.", 16, grey
    )
    text(
        56,
        690,
        "Расчёт относится к модели одноимённо заряженных дираковских частиц в ведущем порядке.",
        16,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
