"""Source-specific calibration intervals for the three nontrivial sign patterns."""

from fractions import Fraction as Q


def figure(r):
    table = r["geometry"]["catalogue"]["profiles"]
    ink, soft, blue, orange, grid = "#132f43", "#435e73", "#235bab", "#af4319", "#d9e3e8"
    rows = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="757" viewBox="0 0 1200 757" role="img" aria-labelledby="title desc">',
        '<title id="title">Когда оба источника могут пропустить одну и ту же связь?</title>',
        '<desc id="desc">В первом профиле отношение коэффициентов одинаково для Земли и Солнца. В двух других профилях допустимые интервалы не пересекаются.</desc>',
        '<rect width="1200" height="757" fill="#fafcfc"/>',
        '<g font-family="Arial,DejaVu Sans,sans-serif">',
    ]

    def text(x, y, title, size=18, color=ink, weight=400, anchor="start"):
        rows.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}" text-anchor="{anchor}">{title}</text>'
        )

    def line(x, y, u, v, color, w=1):
        rows.append(
            f'<path d="M{x:.2f} {y}L{u:.2f} {v}" stroke="{color}" stroke-width="{w}" stroke-linecap="round"/>'
        )

    text(42, 38, "PHYSICS CAS   /   078    •    Свободное падение TA6V и PtRh", 16, soft, 700)
    text(40, 86, "Когда дополнительный вклад исчезает у обоих источников?", 34, ink, 700)
    text(
        42,
        125,
        "Для взаимного сокращения нужен один и тот же коэффициент ρ в уравнении c₁ + ρ c₂ = 0.",
        21,
        soft,
    )
    text(
        42,
        155,
        "Полосы показывают весь диапазон ρ при принятых неопределённостях. У каждой строки своя шкала.",
        18,
        soft,
    )
    for n, (k, ticks, explain) in enumerate(
        (
            ("mixPPN", [0.27, 0.28, 0.29, 0.30, 0.31, 0.32, 0.33], "Возможен общий ноль"),
            ("mixPNP", [0, 1500, 3000, 4500, 6000, 7500], "Диапазоны разделены"),
            ("mixPNN", [0, 5000, 10000, 15000, 20000, 25000], "Диапазоны разделены"),
        )
    ):
        y = 187 + 163 * n

        def x(t, ticks=ticks):
            return 354 + 786 * (t - ticks[0]) / (ticks[-1] - ticks[0])

        line(42, y, 1158, y, grid)
        text(42, y + 56, k, 25, ink, 700)
        text(42, y + 89, explain, 16, soft)
        for tick in ticks:
            u = x(tick)
            line(u, y + 28, u, y + 109, grid)
            label = f"{tick:.2f}".replace(".", ",") if not n else f"{tick:,}".replace(",", " ")
            text(u, y + 137, label, 16, soft, 400, "middle")
        for j, (src, label, color) in enumerate(
            (("Earth", "Земля", blue), ("Sun", "Солнце", orange))
        ):
            h = y + 46 + j * 46
            lo, hi = [x(float(Q(v))) for v in table[k]["sources"][src]["ratio"]]
            text(311, h + 6, label, 18, color, 700, "end")
            rows.append(
                f'<rect x="{lo:.2f}" y="{h - 9}" width="{hi - lo:.2f}" height="18" rx="2" fill="{color}"/>'
            )
        if n == 0:
            a = x(2 / 7)
            line(a, y + 23, a, y + 111, ink, 2)
            text(a + 7, y + 25, "2/7", 16, ink, 700)
    line(42, 679, 1158, 679, grid)
    text(
        42,
        711,
        "Верхняя строка допускает сокращение при c₁ = −2 и c₂ = 7. В двух нижних общий ноль требует c₁ = c₂ = 0.",
        18,
        ink,
        700,
    )
    text(
        42,
        738,
        "Здесь c₁ и c₂ — целые суммы произведений ориентаций. Спектральные сигналы в исследовании искусственные.",
        16,
        soft,
    )
    return "\n".join([*rows, "</g>", "</svg>", ""])
