"""Separate retrospective training, extrapolation and full-series compatibility."""

from fractions import Fraction as Q
from math import floor

from .pendulum_inputs import NAMES


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Проверка динамики на более поздних часах</title>',
        '<desc id="d">Пять ранних решений пропускают все восемь новых окон. Повторный подбор позволяет согласовать четыре из пяти моделей со всеми окнами.</desc>',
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

    text(58, 48, "PHYSICS CAS    /    093     •     ГЕОМЕТРИЯ И ЧАСЫ", 15, teal, 700)
    text(58, 101, "Подбор по 94 окнам не предсказал следующие восемь", 35, ink, 700)
    text(
        58,
        142,
        "Часы Yb⁺ E3 / Sr    ·    допуск k = 2    ·    требуем попадания в каждый момент внутри окна",
        20,
        grey,
    )
    path("M58 174H1142")
    text(58, 208, "Геометрия", 18, ink, 700)
    text(245, 208, "Ранний подбор", 18, ink, 700)
    text(685, 208, "Выше допуска¹", 18, ink, 700, "end")
    text(793, 208, "Подбор заново", 18, ink, 700)
    text(1140, 208, "Запас²", 18, ink, 700, "end")
    text(58, 235, "n / m", 16, grey)
    text(245, 235, "ранние", 16, grey)
    text(378, 235, "поздние", 16, grey)
    text(685, 235, "минимум, 10⁻¹⁸", 16, grey, 400, "end")
    text(793, 235, "все окна", 16, grey)
    text(1140, 235, "10⁻¹⁸", 16, grey, 400, "end")
    path("M735 190V531", line, 2)
    for i, k in enumerate(NAMES):
        h = 280 + 54 * i
        u = metadata["source"]["early" + k]
        v = metadata["source"]["all" + k]
        z = results["all" + k]
        n = z["dimension"]
        m = z["calibration"]["matched"]["frequency"]
        path(f"M58 {h - 32}H706 M765 {h - 32}H1142")
        label = {"single": "S", "dualA": "A", "dualB": "B", "square": "C", "double": "D"}[k]
        text(58, h, label, 21, ink, 700)
        text(99, h, f"{n} / {m}", 20, grey)
        text(245, h, f"{u['early']['inside']} / 94", 20, teal, 700)
        text(378, h, f"{u['late']['inside']} / 8", 20, red, 700)
        lower = Q(u["late"]["min_phase_excess"])
        rect(472, h - 16, round(2.35 * float(lower), 2), 15, "#e7a697")
        text(685, h, f"{floor(lower * 100) / 100:.2f}".replace(".", ","), 20, red, 700, "end")
        n = sum(v[g]["inside"] for g in ("early", "late"))
        c = teal if n == 102 else red
        text(793, h, f"{n} / 102", 20, c, 700)
        margin = min(Q(v[g]["margin"][0]) for g in ("early", "late"))
        text(1140, h, f"{floor(100 * margin) / 100:+.2f}".replace(".", ","), 20, c, 700, "end")
    path("M58 529H1142")
    text(
        58,
        569,
        "¹ Нижняя граница превышения во всех поздних окнах, даже при смене фазы быстрого колебания.",
        18,
        ink,
    )
    text(
        58,
        602,
        "² Нижняя оценка запаса до ближайшей границы после подбора по всей серии. Округлено вниз.",
        18,
        ink,
    )
    text(
        58,
        645,
        "n — число окружностей, m — гармоника быстрой моды. Для каждого варианта выбрано одно решение.",
        17,
        grey,
    )
    text(
        58,
        679,
        "Ретроспективный тест. Геометрии и критерий уже изучались на полной серии.",
        17,
        grey,
    )
    return "\n".join(svg + ["</g></svg>", ""])
