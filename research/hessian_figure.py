"""Show symmetry coverage and the very different scales of two linear modes."""

from fractions import Fraction as Q
from math import ceil, floor, log10

from .pendulum_inputs import NAMES


def exponent(k):
    return str(k).translate(str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹"))


def figure(results, audit):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Как симметрия ограничивает матрицу масс</title>',
        '<desc id="d">У 176 вариантов смешивание защищено внутри каждого блока, ещё у 16 нужна общая симметрия. Снизу пять верхних границ на модуль синуса двойного угла.</desc>',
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

    text(52, 43, "PHYSICS CAS     /     ИССЛЕДОВАНИЕ 101", 15, teal, 700)
    text(52, 94, "Когда поправки могут смешать два поля?", 36, ink, 700)
    text(52, 132, "512 вариантов исходного каталога с учётом знака петлевого вклада", 20, grey)
    gold = "#d39a2e"
    n = audit["total"]
    t = audit["classified"]
    x = 52
    for count, color in (
        (t["block"], teal),
        (t["together"], gold),
        (n - t["block"] - t["together"], red),
    ):
        w = 1096 * count / n
        rect(x, 157, w - 2, 32, color)
        text(x + w / 2, 180, str(count), 17, ink if color == gold else "white", 700, "middle")
        x += w
    for x, c, s in (
        (52, teal, "Защита по блокам"),
        (378, gold, "Нужна общая симметрия"),
        (790, red, "Любая матрица масс"),
    ):
        rect(x, 216, 14, 14, c)
        text(x + 24, 229, s, 18, ink, 600)
    path("M52 257H1148")
    text(52, 300, "Пять моделей часов без дополнительных поправок", 26, ink, 700)
    text(52, 333, "Модуль sin(2θ) по логарифмической шкале", 17, grey)
    text(815, 333, "Не выше", 17, grey, 600, "middle")
    text(1026, 333, "Период в годах¹", 17, grey, 600, "middle")

    def scale(k):
        return 104 + 85 * (k + 30)

    for i in range(-30, -22):
        x = scale(i)
        path(f"M{x} 354V560")
        text(x, 585, "10" + exponent(i), 15, grey, 400, "middle")
    for i, k in enumerate(NAMES):
        v = results["mass" + k]["window"]
        y = 373 + 42 * i
        text(53, y + 7, "SABCD"[i], 20, ink, 700)
        top = Q(v["sin2_max"])
        a = scale(log10(float(audit["calibrations"][k]["sin2"])))
        b = scale(log10(top))
        path(f"M104 {y}H{b:.2f} M{b:.2f} {y - 9}v18", teal, 2.5)
        svg.append(f'<circle cx="{a:.2f}" cy="{y}" r="5.5" fill="{teal}"/>')
        p = floor(log10(top))
        q = ceil(top * 10 ** (2 - p))
        s = str(q // 100) + "," + f"{q % 100:02d}" + " · 10" + exponent(p)
        text(815, y + 6, s, 18, teal, 700, "middle")
        x1, x2 = [Q(u) / Q("365.25") for u in v["slow_days"]]
        text(1026, y + 6, f"{floor(x1)}–{ceil(x2)}", 18, ink, 500, "middle")
    text(
        52,
        630,
        "Точка — контрольный расчёт при H = 20 ГэВ и D = −6. Черта справа — граница для всего диапазона.",
        16,
        grey,
    )
    text(
        52,
        662,
        "¹ Для медленной моды. Быстрая совершает одно малое колебание за 63–64 суток.",
        16,
        grey,
    )
    text(
        52, 692, "Параметры взяты из исследования 093. Оба периода рассчитаны по модели.", 16, grey
    )
    return "\n".join([*svg, "</g></svg>", ""])
