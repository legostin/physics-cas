"""Fixed energy and two opposite local gravitational responses."""

from fractions import Fraction as Q
from html import escape


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Одинаковая связь, разный отклик гравитации</title>',
        '<desc id="d">Для положительного x кривая повторно пересекает исходный уровень калибровочной связи. При изменении энергии и сохранении этой связи квадрат массы Планка растёт в первой точке и убывает во второй.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{escape(s)}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    def fmt(t):
        return t.replace(".", ",").replace("-", "−")

    def mean(row):
        return float((Q(row[0]) + Q(row[1])) / 2)

    text(53, 53, "Одинаковая связь, разный отклик гравитации", 34, ink, 700)
    text(
        54,
        91,
        "Непрерывное изменение потоков в ведущем потенциале. Показана область x > 0.",
        20,
        grey,
    )
    path("M54 119H1146")
    text(54, 162, "1. При нулевой энергии", 22, ink, 700)
    text(54, 193, "Отклонение g₄² от исходного значения", 17, grey)
    text(724, 162, "2. При неизменном g₄²", 22, ink, 700)
    text(724, 193, "Отклик (M₄ ℓ₁₁)² на рост энергии", 17, grey)
    path("M688 149V536", line)

    def px(x):
        return round(119 + x * 4.5, 2)

    def py(y):
        return round(437 - 17 * y, 2)

    for y in (-3, 0, 3, 6, 9, 12):
        path(f"M119 {py(y)}H637", ink if y == 0 else line, 1.5 if y == 0 else 1)
        text(106, py(y) + 5, fmt(f"{y} %"), 15, grey, 400, "end")
    for x in (0, 20, 40, 60, 80, 100):
        path(f"M{px(x)} 233V488", line)
        text(px(x), 515, str(x), 15, grey, 400, "middle")
    text(645, 515, "x", 18, ink, 700)
    vals = metadata["positive_trace_ppm_at_zero"]
    path("M" + " L".join(f"{px(x)} {py(ppm / 10000)}" for x, ppm in vals), ink, 3.5)
    roots = results["exact"]["solutions"][:2]
    for i, (row, c) in enumerate(zip(roots, (teal, red), strict=True)):
        x = mean(row["x"])
        y = py(0)
        svg.append(
            f'<circle cx="{px(x)}" cy="{y}" r="8" fill="{c}" stroke="white" stroke-width="2"/>'
        )
        tx = px(x) + (10 if not i else -10)
        text(tx, 408, fmt(f"x ≈ {x:.2f}"), 17, c, 700, "start" if not i else "end")
        z = 246 + 143 * i
        text(724, z, fmt(f"x ≈ {x:.2f}"), 19, c, 700)
        mass = mean(row["planck_squared"]) / 1e14
        text(1145, z, fmt(f"{mass:.5f} × 10¹⁴"), 18, ink, 500, "end")
        path(f"M724 {z + 49}H1144", line)
        slope = 1e6 * mean(row["response"]["energy"]["log_planck_squared"])
        left = 933
        tip = round(left + 1.75 * slope, 2)
        path(f"M{left} {z + 29}V{z + 69}", grey, 1.5)
        rect(min(left, tip), z + 41, abs(tip - left), 16, c)
        text(724, z + 99, fmt(f"{slope:+.1f} ppm на единицу энергии"), 17, c, 700)
    text(724, 528, "Единица энергии равна 10⁻³⁶ M₄⁴.", 16, grey)
    rect(54, 564, 1092, 111, "#e8f1f4")
    text(78, 603, "Две точки при x > 0 и ещё две при x < 0", 22, ink, 700)
    text(
        78,
        637,
        "Кривая слева получена численно. Интервалы подтверждают четыре решения и знаки",
        17,
        ink,
    )
    text(78, 660, "локальных производных. Для целых потоков нужно заново найти минимум.", 17, ink)
    svg.append("</g></svg>\n")
    return "\n".join(svg)
