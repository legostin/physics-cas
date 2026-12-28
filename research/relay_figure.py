"""Piecewise-affine sufficient error threshold versus signed response."""

from fractions import Fraction as Q

from physics_cas.relay import fixed


def figure(r):
    data = r["standard"]["channels"]["E3_E2"]
    ink, muted = "#152f43", "#485c70"
    colors = {"a": "#ad4927", "b": "#006f6b"}
    gray = "#cad4da"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="752" viewBox="0 0 1200 752" role="img" aria-labelledby="title desc">',
        '<title id="title">Проверка переноса волны из E3/Sr в E3/E2</title>',
        '<desc id="desc">Минимальный множитель ошибок растёт с положительным откликом у A и B. Предсказанное значение проходит порог 2. Постоянный уровень проходит с запасом. Отрицательные отклики проверены после открытия измерений.</desc>',
        '<rect width="1200" height="752" fill="#fafbf9"/>',
        '<g font-family="Arial, DejaVu Sans, sans-serif">',
    ]

    def text(x, y, label, size=17, color=ink, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{label}</text>'
        )

    def line(x, y, z, t, color=gray, width=1, dash="none"):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f}L{z:.2f} {t:.2f}" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}"/>'
        )

    def f(q, d=3):
        return f"{float(Q(q)):.{d}f}".replace(".", ",").replace("-", "−")

    def x(t):
        return 80 + 300 * (float(t) + 1.35)

    def y(k):
        return 560 - 300 * (float(k) - 1)

    def dot(t, k, color):
        svg.append(
            f'<circle cx="{x(t):.2f}" cy="{y(k):.2f}" r="6" fill="{color}" stroke="white" stroke-width="2"/>'
        )

    text(44, 48, "Перенос сигнала между атомными часами", 31, ink, 700)
    text(
        45,
        83,
        "E3/E2   ·   11 измерений   ·   Окна ±0,5 суток   ·   Один общий уровень без наклона",
        19,
        muted,
    )
    text(46, 133, "Достаточный множитель неопределённостей k", 19, ink, 700)
    svg.append(f'<rect x="{x(-1.35)}" y="{y(2.25)}" width="405" height="375" fill="#eef1f4"/>')
    for v in (1, 1.25, 1.5, 1.75, 2, 2.25):
        line(
            x(-1.35),
            y(v),
            x(1.05),
            y(v),
            ink if v == 2 else gray,
            1.6 if v == 2 else 1,
            "6 4" if v == 2 else "none",
        )
        text(68, y(v) + 5, f(v, 2), 15, muted, 400, "end")
    for t in (-1, -0.5, 0, 0.5, 1):
        line(x(t), y(2.25), x(t), y(1), muted if not t else gray)
        text(x(t), y(1) + 26, f(t, 1), 16, ink, 400, "middle")
    gain = Q(data["profiles"]["mixPPP"])
    null = Q(data["null"]["some"]["required"][0])
    line(x(gain), y(2.25), x(gain), y(1), muted, 1.5, "4 5")
    line(x(-1.35), y(null), x(1.05), y(null), muted, 1.5, "4 5")
    text(x(gain), 170, "Прогноз  +" + f(gain), 16, ink, 700, "middle")
    text(440, 627, "Коэффициент отклика c", 18, ink, 700, "middle")
    for key, col in colors.items():
        m = data["models"][key]["inferred"]
        for sig, label, bound in [(-1, "negative", Q("1.35")), (1, "positive", Q("1.05"))]:
            segs = m[label]["inner"]["segments"]
            nodes = [Q(a) for a, *_ in segs if Q(a) < bound] + [bound]

            def k(t, segs=segs):
                return max(Q(b) + t * Q(g) for _, b, g, _ in segs)

            path = " ".join(f"{x(sig * t):.2f},{y(k(t)):.2f}" for t in nodes)
            dash = "10 7" if key == "a" else "none"
            svg.append(
                f'<polyline points="{path}" fill="none" stroke="{col}" stroke-width="3.7" stroke-dasharray="{dash}" stroke-linejoin="round"/>'
            )
    for key, col in colors.items():
        best = data["models"][key]["inferred"]["negative"]["inner"]["best"]
        t, v = -Q(best["magnitude"]), Q(best["required"])
        dot(t, v, col)
        text(x(t), y(v) + (25 if key == "a" else -16), f(v), 16, col, 700, "middle")
    dot(0, null, ink)
    line(837, 154, 837, 625)
    text(870, 188, "Задано до проверки", 21, ink, 700)
    text(870, 225, "Порог", 18, muted)
    text(1146, 225, "2,000", 19, ink, 700, "end")
    text(870, 266, "Контроль  c = 0", 18, muted)
    text(1146, 266, f(null), 19, ink, 700, "end")
    for i, (key, col) in enumerate(colors.items()):
        h = 310 + 40 * i
        line(870, h - 6, 917, h - 6, col, 4, "10 7" if not i else "none")
        text(930, h, "Сигнал " + key.upper(), 18, col, 700)
        text(1146, h, f(fixed(data, key, "mixPPP")["some"]["required"][1]), 19, col, 700, "end")
    line(868, 387, 1150, 387)
    text(870, 428, "После проверки", 21, ink, 700)
    for i, txt in enumerate(
        [
            "При c &gt; 0 обеим формам",
            "нужен больший допуск,",
            "чем константе.",
            "Слева от нуля знак",
            "противоречит модели.",
        ]
    ):
        text(870, 467 + 28 * i, txt, 18, muted)
    line(44, 656, 1156, 656)
    text(
        45,
        691,
        "Чем ниже кривая, тем меньше нужен допуск. В каждом окне можно выбрать один момент.",
        18,
    )
    text(
        45,
        722,
        "Серая область показывает смену знака. Поиск по c проведён после открытия архива Lange et al.",
        17,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])
