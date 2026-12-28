"""Independent one-dimensional restrictions and four cross-instrument checks."""

from fractions import Fraction as Q


def figure(r):
    ink = "#172e42"
    muted = "#455d72"
    bad = "#9f3b35"
    good = "#006657"
    paper = "#f8faf9"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="744" viewBox="0 0 1200 744" role="img" aria-labelledby="title desc">',
        '<title id="title">Две моды с неизвестным углом смешивания</title>',
        '<desc id="desc">Три отдельных границы по 98 окнам и четыре проверки в других сериях. У двух примеров все окна проходят целиком.</desc>',
        f'<rect width="1200" height="744" fill="{paper}"/>',
        '<g font-family="Arial, DejaVu Sans, sans-serif">',
    ]

    def text(x, y, label, size=17, color=ink, bold=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" font-weight="{bold}" text-anchor="{anchor}">{label}</text>'
        )

    def bar(x, y, w, h, c):
        svg.append(f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="{h}" rx="5" fill="{c}"/>')

    def f(v, d=2):
        return f"{float(Q(v)):.{d}f}".replace(".", ",")

    text(44, 48, "Какие параметры допускают 98 окон PTB", 30, ink, 700)
    text(
        45,
        82,
        "Доля энергии до 1%   ·   Один параметр меняется за раз   ·   У каждой строки своя шкала",
        18,
        muted,
    )
    cases = [
        (
            "Предел периода, сутки",
            "k = 2,  J = 0",
            6000,
            6500,
            r["period"]["input"]["law"]["period"],
            r["early"]["input"]["wave"]["slow"],
            2,
        ),
        (
            "Сдвиг калибровки J",
            "k = 2,  T ≤ 6000 суток",
            0,
            60,
            r["calibration"]["input"]["jump"],
            r["jump"]["jump_used"],
            2,
        ),
        ("Множитель допуска k", "J = 0,  T ≤ 6000 суток", 2, 2.006, "2.003", "2.004916", 6),
    ]
    for j, (label, sub, lo, hi, a, b, d) in enumerate(cases):
        y = 143 + 82 * j

        def x(v, lo=lo, hi=hi):
            return 359 + 744 * (float(Q(v)) - lo) / (hi - lo)

        text(46, y - 6, label, 20, ink, 700)
        text(46, y + 20, sub, 16, muted)
        bar(x(lo), y - 6, x(a) - x(lo), 12, bad)
        bar(x(a), y - 6, x(b) - x(a), 12, "#c5cfd6")
        svg.append(f'<circle cx="{x(b):.2f}" cy="{y}" r="9" fill="{good}"/>')
        text(x(lo), y + 29, str(lo), 16, muted, 400, "middle")
        text(x(a), y - 19, f(a, 3 if j == 2 else 0), 17, bad, 700, "middle")
        text(x(b), y - 19, f(b, d), 17, good, 700, "middle")
    for i, (clr, txt) in enumerate(
        [
            (bad, "Исключено"),
            (muted, "Граница пока неизвестна"),
            (good, "Пример при выборе момента в окне"),
        ]
    ):
        x = [46, 310, 700][i]
        bar(x, 361, 18, 12, clr if i != 1 else "#c5cfd6")
        text(x + 28, 373, txt, 16, clr)
    bar(43, 400, 1114, 1, "#cad5d9")
    text(44, 441, "Проверка других серий при периоде 7600 суток", 26, ink, 700)
    text(
        46,
        473,
        "У всех четырёх траекторий первые 98 окон проходят целиком. A и B подбирались по всем 102 окнам.",
        17,
        muted,
    )
    headings = ["Модель", "NPL · 2022", "NPL · 2023", "PTB / NPL · 2023", "Sr3 · 2025"]
    for i, h in enumerate(headings):
        text(143 + 224 * i, 516, h, 17, ink, 700, "middle")
    for j, (k, label) in enumerate([("north", "X"), ("south", "Y"), ("a", "A"), ("b", "B")]):
        y = 549 + j * 40
        text(143, y, label, 18, ink, 700, "middle")
        data = r[k + "_more"]["rows"]
        for i, (g, n) in enumerate(
            [
                ("NPL_E3_NPL_Sr1", "rocitSeven"),
                ("NPL_E3_NPL_Sr1", "marchEight"),
                ("PTB_E3_NPL_Sr1", "marchTen"),
                ("Srnew", "laserTwo"),
            ]
        ):
            test = data[g][n]
            yes = test["status"] == "all"
            x = 367 + 224 * i
            bar(x - 103, y - 22, 206, 32, "#ddf0ea" if yes else "#f8e5e0")
            text(
                x,
                y,
                "всё окно" if yes else "зазор " + f(test["gap"]),
                16,
                good if yes else bad,
                600,
                "middle",
            )
    text(
        45,
        720,
        "Зазор дан в единицах 10⁻¹⁸ абсолютного отношения E3/Sr. Общая калибровка, k = 2.",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])
