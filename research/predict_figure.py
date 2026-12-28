"""One time axis. The open interval need not consist of allowed periods."""

from fractions import Fraction as Q


def figure(checks):
    ink, sub, rule, red, teal = "#132d42", "#435c70", "#d4dce1", "#b04925", "#006f6b"
    gray = "#edf1f4"
    s = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="670" viewBox="0 0 1200 670" role="img" aria-labelledby="title desc">',
        '<title id="title">Насколько длинный период нужен для переноса между часами</title>',
        '<desc id="desc">У каждой строки слева красная граница исключения, справа один проверенный пример. Для совместимости во всём окне исключены периоды до 9700 суток, есть пример при 9725,61 суток.</desc>',
        '<rect width="1200" height="670" fill="#fcfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, t, size=17, color=ink, weight=400, anchor="start"):
        s.append(
            f'<text x="{x:.2f}" y="{y}" fill="{color}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{t}</text>'
        )

    def line(x, y, a, b, color=rule, w=1):
        s.append(f'<path d="M{x:.2f} {y} L{a:.2f} {b}" stroke="{color}" stroke-width="{w}"/>')

    def x(v):
        return 275 + (float(v) - 8400) * 0.49

    def f(q, n):
        return f"{float(Q(q)):.{n}f}".replace(".", ",")

    text(42, 53, "Какой период нужен двум часам для общего сигнала?", 30, ink, 700)
    text(
        43,
        92,
        "102 измерения E3/Sr при k = 2  ·  11 измерений E3/E2 с требованием не уступить постоянному уровню",
        18,
        sub,
    )
    line(44, 139, 78, 139, red, 6)
    text(91, 145, "Исключено включительно", 17, red, 600)
    line(399, 139, 435, 139, sub, 3)
    text(449, 145, "Остаётся проверить", 17, sub)
    s.append(f'<circle cx="743" cy="139" r="6" fill="{teal}"/>')
    text(761, 145, "Пример после подбора по обоим рядам", 17, teal, 600)
    for v in range(8400, 10001, 200):
        line(x(v), 190, x(v), 472)
        text(x(v), 497, str(v), 16, sub, 400, "middle")
    text(1127, 497, "сутки", 16, sub, 400, "middle")
    for i, (key, label) in enumerate(
        [("some", "Где-то в окне"), ("centers", "В центре"), ("entire", "Во всём окне")]
    ):
        v = checks["periods"][key]
        a, b = v["excluded_through"], Q(v["witness_at"])
        y = 234 + 95 * i
        text(44, y + 6, label, 19, ink, 650)
        l, h = x(a), x(b)
        line(x(8400), y, l, y, red, 6)
        line(l, y, h, y, sub, 3)
        line(l, y - 10, l, y + 10, red, 3)
        text(l - 6, y - 15, str(a), 18, red, 700, "end")
        s.append(
            f'<circle cx="{h:.2f}" cy="{y}" r="7" fill="{teal}" stroke="white" stroke-width="2"/>'
        )
        text(h + 9, y - 15, f(b, 2), 18, teal, 700)
    s.append(f'<rect x="40" y="529" width="1120" height="111" rx="8" fill="{gray}"/>')
    text(
        62,
        563,
        "Короткие периоды исключены для всех фаз и углов смешивания в заданной модели.",
        19,
        ink,
        700,
    )
    text(
        62,
        593,
        "Условие относится к более медленной из двух мод при доле энергии до 1 %. Слева шкала обрезана.",
        16,
        sub,
    )
    text(
        62,
        618,
        "Точка подтверждает один набор параметров. Между границами могут оставаться разрывы.",
        16,
        sub,
    )
    return "\n".join(s + ["</g></svg>", ""])
