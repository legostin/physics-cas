"""Levels on two energy axes. Only admissible choices are shown."""

from fractions import Fraction as Q


def number(pair):
    return float(sum(map(Q, pair)) / 2)


def label(x):
    return f"{x:.3f}".replace(".", ",").replace("-", "−")


def figure(results, controls):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Промежуточные минимумы в двух окнах энергии</title>',
        '<desc id="d">На каждой шкале крайние уровни воспроизводят соседние точки последовательности с постоянными смешанными потоками. Зелёный уровень получен при смене знака первой пары.</desc>',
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

    text(
        56,
        48,
        "PHYSICS CAS     /     108                                          ДИСКРЕТНЫЕ ПОТОКИ     •     М-ТЕОРИЯ",
        15,
        teal,
        700,
    )
    text(54, 99, "Между уровнями из препринта есть ещё один минимум", 36, ink, 700)
    text(
        56,
        134,
        "Энергия в единицах 10⁻³⁶ M₄⁴. Для каждой точки заново найдены значения одиннадцати полей.",
        18,
        grey,
    )

    def panel(key, control, name, y, lo, hi):
        points = results[key]["rows"]

        def pos(energy):
            return round(72 + 1040 * (energy - lo) / (hi - lo), 3)

        text(56, y, name, 21, ink, 700)
        text(
            1142,
            y,
            "Полный шаг     " + label(number(control["baseline"]["gap"])),
            17,
            grey,
            600,
            "end",
        )
        base = y + 96
        path(f"M72 {base}H1112", grey, 1.4)
        for i in range(lo, hi + 1):
            x = pos(i)
            if i == 0:
                path(f"M{x} {base - 65}V{base + 45}", red, 1.5, 'stroke-dasharray="4 4"')
                text(x, base + 61, "0", 15, red, 700, "middle")
            else:
                path(f"M{x} {base - 5}v10", grey)
                text(x, base + 23, str(i).replace("-", "−"), 13, grey, 400, "middle")
        xs = []
        for row in points:
            energy = number(row["energy"])
            x = pos(energy)
            xs.append(x)
            left = row["flux"][0] < 0
            color = teal if left else ink
            if left:
                path(f"M{x} {base - 12}l12 12 -12 12 -12 -12Z", teal, 2)
                rect(x - 4, base - 4, 8, 8, teal)
            else:
                svg.append(f'<circle cx="{x}" cy="{base}" r="8" fill="{ink}"/>')
            text(x, base - 35, label(energy), 26, color, 700, "middle")
            text(x, base + 56, "G = " + str(row["flux"][2]), 16, color, 600, "middle")
        for i, segment in enumerate(control["split"]):
            a, b = xs[i] + 25, xs[i + 1] - 25
            mid = (a + b) / 2
            path(f"M{a} {base - 28}v12h{mid - 49 - a}M{mid + 49} {base - 16}H{b}v-12", grey, 1)
            text(mid, base - 10, label(number(segment["gap"])), 17, grey, 500, "middle")

    panel("demo", controls["near_zero"], "Вблизи нуля", 193, -2, 5)
    path("M56 377H1144")
    panel("near", controls["near_paper_minimum"], "Вблизи исходного примера авторов", 417, 69, 76)
    rect(54, 604, 1092, 92, "#e7f2ef")
    text(
        75,
        638,
        "Круги  ·  исходные смешанные потоки",
        18,
        ink,
        600,
    )
    text(620, 638, "Ромбы  ·  меняем знаки p₁ и p′₁", 18, teal, 600)
    text(
        75,
        671,
        "G — эффективный поток. Показан исходный потенциал средних полей. Поправки могут изменить порядок.",
        16,
        grey,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"
