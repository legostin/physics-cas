"""Plot the calibration frontier and the independent energy limits in the same units."""

from fractions import Fraction as Q

from physics_cas.hierarchy_fit import query


def figure(r):
    data = r["standard"]
    paths = data["frontier"]
    models = data["levels"][0]["models"]
    high = Q(models["mixPPP"]["amplitude_cap"])
    low = Q(models["mixPNP"]["amplitude_cap"])
    at = Q(data["calibration"][str(high)]["minimum"])
    ink, muted, blue, red, green, grid = (
        "#132f43",
        "#445e70",
        "#244f99",
        "#bb431b",
        "#00735c",
        "#d7e3e6",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1224" height="676" viewBox="0 0 1224 676" role="img" aria-labelledby="title desc">',
        '<title id="title">Зависимость требуемой амплитуды от сдвига калибровки</title>',
        '<desc id="desc">Пределы двух откликов при доле до одного процента и периодах до 6000 суток. При слабом отклике амплитуды недостаточно при любом сдвиге.</desc>',
        '<rect width="1224" height="676" fill="#fbfcfc"/>',
        '<g font-family="Arial,DejaVu Sans,sans-serif">',
    ]

    def text(x, y, title, size=17, color=ink, bold=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" font-weight="{bold}" fill="{color}" text-anchor="{anchor}">{title}</text>'
        )

    def line(x, y, u, v, c, w=1, extra=""):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{c}" stroke-width="{w}" fill="none" stroke-linecap="round" {extra}/>'
        )

    def dot(x, y, c):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5.5" fill="{c}" stroke="white" stroke-width="1.5"/>'
        )

    def fmt(x, n=2):
        return f"{float(x):.{n}f}".replace(".", ",")

    def X(d):
        return 90 + float(d) * 3.62

    def Y(a):
        return 531 - 26 * float(a)

    text(
        39,
        39,
        "PHYSICS CAS     /     077     •     94 сравнения Sr1 и 4 кампании Sr4",
        16,
        muted,
        700,
    )
    text(39, 82, "Сколько сигнала остаётся после поправки калибровки?", 33, ink, 700)
    text(
        39,
        116,
        "Одна прямая для обеих серий. Допуск ±2u с учётом округления. Обе оси в единицах 10⁻¹⁸ отношения частот.",
        18,
        muted,
    )
    text(42, 159, "Амплитуда", 17, ink, 700)
    for i in range(0, 15, 2):
        line(X(0), Y(i), X(190), Y(i), grid)
        text(X(0) - 15, Y(i) + 5, i, 16, muted, 400, "end")
    for j in range(0, 181, 20):
        line(X(j), Y(14), X(j), Y(0), grid)
        text(X(j), Y(0) + 26, j, 16, muted, 400, "middle")
    line(X(0), Y(high), X(190), Y(high), green, 2.8)
    line(X(0), Y(low), X(190), Y(low), red, 2.8)
    line(X(at), Y(high), X(at), Y(0), muted, 1.5, 'stroke-dasharray="5 6"')
    levels = [Q(v[0]) for v in paths["positive"]["vertices"]] + [Q(190)]
    points = [(X(x), Y(query(paths, x))) for x in levels]
    svg.append(
        '<polyline stroke="'
        + blue
        + '" stroke-width="4" fill="none" points="'
        + " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        + '"/>'
    )
    for x, y in points[:-1]:
        dot(x, y, blue)
    dot(X(at), Y(high), green)
    text(X(0) + 5, Y(query(paths, 0)) - 13, fmt(query(paths, 0)), 17, blue, 700)
    text(X(at) + 8, Y(0) - 10, fmt(at), 16, ink, 700)
    text(X(178), Y(query(paths, 190)) - 12, fmt(query(paths, 190)), 17, blue, 700, "middle")
    text(430, 596, "Допустимая разность калибровок", 18, ink, 700, "middle")
    for i, (name, c, s, h) in enumerate(
        [
            ("Требуют часы", blue, "Минимум после удаления", "сдвига и общего дрейфа."),
            (
                "Сильный отклик",
                green,
                "Предел " + fmt(high) + ". Конфликт при",
                "сдвиге меньше " + fmt(at) + ".",
            ),
            (
                "Слабый отклик",
                red,
                "Предел " + fmt(low) + ". Ниже минимума",
                "даже при свободном сдвиге.",
            ),
        ]
    ):
        y = 200 + i * 122
        line(822, y - 6, 852, y - 6, c, 4)
        text(866, y, name, 20, c, 700)
        text(823, y + 32, s, 18, ink)
        text(823, y + 58, h, 18, ink)
    text(
        40,
        648,
        "Условия пределов     •     доля энергии до 1%     •     периоды до 6 000 суток     •     чистый смешанный отклик     •     без потерь",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>"]) + "\n"
