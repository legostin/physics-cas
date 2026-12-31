"""Exact trial polynomial on the real interpolation of two lattice pairs."""

from fractions import Fraction as Q


def figure(results, controls):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Конечная поправка к степенному закону</title>',
        '<desc id="d">Нормированная пробная энергия для двух секторов. При росте второго потока в пять раз первый пример меняет знак, второй остаётся положительным.</desc>',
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

    def dot(x, y, c):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="6" stroke="#fbfcfa" stroke-width="2" fill="{c}"/>'
        )

    def real(s):
        return float(sum(map(Q, s)) / 2)

    text(54, 44, "PHYSICS CAS    /    112     •     КВАНТОВАННЫЕ ПОТОКИ", 15, teal, 700)
    text(52, 94, "Как меняется энергия при переносе полей", 36, ink, 700)
    text(
        54,
        130,
        "Второй поток умножаем на r, первый и третий делим на r. На графике убран общий множитель r¹⁴.",
        19,
    )
    path("M54 154H1146")
    text(54, 193, "Vпроб / r¹⁴", 21, ink, 700)
    text(196, 193, "в единицах 10⁻³⁶ M₄⁴", 17, grey)
    left, right = 112, 689
    top, bottom = 221, 557
    X = lambda x: left + (x - 1) * (right - left) / 4
    Y = lambda y: top + (80 - y) * (bottom - top) / 140
    for t in range(-60, 81, 20):
        y = Y(t)
        path(f"M{left} {y}H{right}", grey if t == 0 else line, 1.4 if t == 0 else 0.9)
        text(left - 17, y + 6, str(t).replace("-", "−"), 15, grey, 400, "end")
    for j in range(1, 6):
        x = X(j)
        path(f"M{x} {bottom}v6", grey)
        text(x, bottom + 30, j, 16, ink, 600, "middle")
    text(401, 621, "Множитель второго потока r", 17, grey, 400, "middle")
    for key, c in (("control", teal), ("jump", red)):
        r = results[key]
        e = real(r["row"]["energy"])
        A, J = real(r["A"]), real(r["J"])

        def value(x, e=e, A=A, J=J):
            return e + (1 / x - 1) * ((1 + 1 / x) * A - J)

        points = " ".join(f"{X(1 + i / 64):.2f} {Y(value(1 + i / 64)):.2f}" for i in range(257))
        path("M" + points, c, 3.5)
        for t in (1, 5):
            v = value(t)
            dot(X(t), Y(v), c)
            text(
                X(t) + 15,
                Y(v) + (6 if t == 5 else -8),
                f"{v:+.2f}".replace(".", ",").replace("-", "−"),
                18,
                c,
                700,
            )
    path("M808 189V619")
    text(848, 207, "При r = 5", 24, ink, 700)
    text(848, 239, "Обе пары лежат на решётке", 17, grey)
    for j, (key, c, label) in enumerate(
        (("control", teal, "Знак сохраняется"), ("jump", red, "Энергия меняет знак"))
    ):
        r = results[key]
        y = 288 + 147 * j
        text(848, y, label, 20, c, 700)
        x, n, g = r["row"]["flux"]
        a, b, h = r["destination"]["flux"]
        text(848, y + 34, f"({x}, {n}, {g})  →  ({a}, {b}, {h})", 17, ink)
        text(
            848,
            y + 65,
            "Vпроб ≈ "
            + ("+" if j == 0 else "−")
            + f"{abs(real(r['energy'])) / 10 ** (10 + j):.3f}".replace(".", ",")
            + " × 10⁻²"
            + ("⁶" if j == 0 else "⁵")
            + " M₄⁴",
            18,
            c,
            600,
        )
    path("M848 535H1146")
    text(848, 572, "В пробной конфигурации", 17, grey)
    text(848, 603, "g₄ растёт в 125 раз", 20, ink, 700)
    rect(0, 654, 1200, 66, "#eaf0f1")
    text(
        54,
        694,
        "Между концами потоки вещественные. На правом конце стационарность и устойчивость не предполагаются.",
        17,
        ink,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
