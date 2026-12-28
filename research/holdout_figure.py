"""Sr4 observations with the frozen forecast and a counterexample after removing drift."""

from fractions import Fraction as Q


def figure(report):
    ink, muted, grid = "#122c40", "#415c6b", "#d3dfe6"
    colors = {"long": "#b84817", "decade": "#34569d", "constant": "#5d6977", "affine": "#85508f"}
    data = "#007966"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1260" height="704" viewBox="0 0 1260 704" role="img" aria-labelledby="title desc">',
        '<title id="title">Четыре сравнения часов PTB и прогнозы из исследования 075</title>',
        '<desc id="desc">Слева прогнозы целиком при допуске двух неопределённостей. Справа совместимые формы с одинаковым постоянным фоном 586 при одной неопределённости.</desc>',
        '<rect width="1260" height="704" fill="#f7f9fa"/>',
        '<g font-family="Arial,DejaVu Sans,sans-serif">',
    ]

    def text(x, y, title, size=17, color=ink, bold=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{bold}" fill="{color}" text-anchor="{anchor}">{title}</text>'
        )

    def line(x, y, u, v, c, width=1):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{c}" stroke-width="{width}" fill="none" stroke-linecap="round"/>'
        )

    def dot(x, y, color, r=5):
        svg.append(f'<circle cx="{x}" cy="{y:.2f}" r="{r}" fill="{color}"/>')

    text(
        40, 40, "PHYSICS CAS     /     076      •      PTB     /     Yb⁺ (E3) и Sr4", 16, muted, 700
    )
    text(40, 84, "Что именно не выдержало проверки на новых часах?", 34, ink, 700)
    text(
        40,
        117,
        "По вертикали отложено отклонение отношения частот от 1,4959916185449 в единицах 10⁻¹⁸.",
        19,
        muted,
    )
    by_name = {k: z["series"]["PTB_E3_Sr4"] for k, z in report["models"].items()}
    rows = report["input"]["series"]["PTB_E3_Sr4"]
    for left, shaped in [(38, False), (640, True)]:
        svg.append(
            f'<rect x="{left}" y="149" width="582" height="471" rx="12" fill="#fff" stroke="{grid}"/>'
        )
        text(left + 24, 186, "После замены фона" if shaped else "Полный прогноз", 25, ink, 700)
        text(
            left + 24,
            214,
            "Общий уровень 586, без дрейфа. Допуск ±1u."
            if shaped
            else "Все параметры зафиксированы. Допуск ±2u.",
            17,
            muted,
        )
        lo, hi, step, level = (550, 620, 10, 1) if shaped else (500, 850, 50, 2)

        def py(y, lo=lo, hi=hi):
            return 509 - 262 * float((Q(y) - lo) / (hi - lo))

        for n in range(lo, hi + 1, step):
            line(left + 73, py(n), left + 550, py(n), grid)
            text(left + 60, py(n) + 5, n, 15, muted, 400, "end")
        for i, epoch in enumerate(("C0", "C1", "C2", "C3")):
            x = left + 128 + 122 * i
            y, u, pad = map(Q, rows[epoch][2:])
            error = u * level + pad
            line(x, py(y - error), x, py(y + error), data, 2)
            for end in (y - error, y + error):
                line(x - 8, py(end), x + 8, py(end), data, 2)
            dot(x, py(y), data)
            text(x, 540, epoch, 17, ink, 700, "middle")
            text(x, 563, ("04.2023", "03.2024", "10.2024", "02.2025")[i], 14, muted, 400, "middle")
            if shaped:
                line(x - 42, py(586), x - 30, py(586), colors["constant"], 4)
            for key, dx in (
                [("long", 18), ("decade", 36)]
                if shaped
                else [("constant", -36), ("affine", -18), ("long", 18), ("decade", 36)]
            ):
                entry = by_name[key]
                if shaped:
                    ends = [586 + Q(z) for z in entry["shape"]["uniform"]["shapes"][epoch]]
                else:
                    ends = entry["full"]["rows"][epoch]["native"]
                a, b = map(py, ends)
                line(x + dx, a, x + dx, b, colors[key], 7)
                if abs(a - b) < 0.5:
                    dot(x + dx, a, colors[key], 3.5)
        text(
            left + 24,
            600,
            "Все три формы допускают этот фон."
            if shaped
            else "Все четыре прогноза исключены на серии.",
            18,
            data if shaped else ink,
            700,
        )
    for x, c, k in [
        (45, data, "измерение"),
        (255, colors["constant"], "постоянная"),
        (480, colors["affine"], "прямая"),
        (654, colors["long"], "long"),
        (810, colors["decade"], "decade"),
    ]:
        dot(x, 651, c)
        text(x + 15, 657, k)
    text(
        40,
        687,
        "Цветные отрезки у моделей охватывают всё окно кампании. u — полная стандартная неопределённость. Шкалы различаются.",
        15,
        muted,
    )
    svg.extend(["</g>", "</svg>"])
    return "\n".join(svg) + "\n"
