"""Projected polygons and a simpler binary test using only two bodies plus reference."""

from fractions import Fraction as Q


def figure(results, audit):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Два способа проверить знак связи при неизвестной амплитуде</title>',
        '<desc id="d">Слева два непересекающихся многоугольника с перекрывающимися проекциями на обе оси. Справа две смеси дают отношения контрастов разных знаков.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{s}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def X(t):
        return round(98 + 510 * (t + Q("3.8")) / Q("2.4"), 2)

    def Y(t):
        return round(513 - 300 * (t + 1) / Q("0.36"), 2)

    def pos(v):
        return round(float(v), 2)

    def label(x, n):
        return f"{float(x):.{n}f}".replace(".", ",").replace("-", "−")

    text(44, 52, "Как отличить знак связи, если движение полей неизвестно", 30, ink, 700)
    text(
        45,
        87,
        "Прогноз для 5 ≤ |D| ≤ 7 при независимом изменении четырёх ядерных коэффициентов в пределах ±30%.",
        18,
        grey,
    )
    path("M45 114H1155")
    text(45, 153, "Две дополнительные пары", 23, ink, 700)
    text(45, 185, "Отношение контраста Rh − TA6V к опорному", 16, grey)
    for i in range(6):
        f = Q(-10, 10) + Q(3 * i, 50)
        y = pos(Y(f))
        path(f"M98 {y} H608")
        text(87, y + 5, label(f, 2), 15, grey, 400, "end")
    for i in range(7):
        f = Q(-38 + 4 * i, 10)
        x = pos(X(f))
        path(f"M{x} 213V513")
        text(x, 539, label(f, 1), 15, grey, 400, "middle")
    path("M98 213V513H608", grey)
    for k, c in (("left", red), ("right", teal)):
        points = " ".join(f"{pos(X(Q(x)))},{pos(Y(Q(y)))}" for x, y in audit["best_hulls"][k])
        svg.append(
            f'<polygon points="{points}" fill="{c}" fill-opacity="0.23" stroke="{c}" stroke-width="2"/>'
        )
    t = results["three"]["triples"]
    a, b, c = map(Q, t["weights"])
    h = sum(map(Q, t["margins"])) / 2
    y1 = pos(Y((h - a + b * Q("3.8")) / c))
    y2 = pos(Y((h - a + b * Q("1.4")) / c))
    svg.append('<clipPath id="plot"><rect x="98" y="213" width="510" height="300"/></clipPath>')
    path(f"M98 {y1}L608 {y2}", ink, 1, 'stroke-dasharray="5 5" clip-path="url(#plot)"')
    text(207, 304, "D &lt; 0", 18, red, 700, "middle")
    path("M217 313L248 380", red, 1.5)
    text(516, 421, "D &gt; 0", 18, teal, 700, "middle")
    path("M512 399L495 309", teal, 1.5)
    text(352, 572, "Отношение контраста Al − Be к опорному", 16, grey, 400, "middle")
    text(
        45,
        615,
        f"Из {t['count']} троек знак различают {t['separated']}. Выше показана лучшая.",
        17,
        ink,
        600,
    )
    path("M643 134V634")
    text(677, 153, "Одна пара смесей", 23, ink, 700)
    text(677, 185, "Расчётные массовые доли", 16, grey)
    d = results["wide"]["rounded"][2]
    for j, (k, palette) in enumerate(
        (("A", ["#265373", "#436a87", "#617c94"]), ("B", ["#68538c", "#514278"]))
    ):
        y = 213 + 64 * j
        text(677, y + 29, k, 19, ink, 700)
        x = 714
        for (name, v), color in zip(sorted(d["pair"][k].items()), palette, strict=False):
            w = pos(Q(v) * 435)
            svg.append(f'<rect x="{pos(x)}" y="{y}" width="{w}" height="45" fill="{color}"/>')
            text(
                pos(x + w / 2), y + 28, f"{name} {label(100 * Q(v), 1)}%", 14, "#fff", 600, "middle"
            )
            x += w
    text(677, 379, "Отношение контраста A − B к опорному", 16, grey)

    def U(t):
        return pos(703 + 435 * (t + Q("0.06")) / Q("0.085"))

    for i in range(-3, 2):
        t = Q(i, 50)
        x = U(t)
        path(f"M{x} 408V524", grey if not i else line, 2 if not i else 1)
        text(x, 550, label(t, 2) if i else "0", 15, grey, 400, "middle")
    for j, (k, color, title) in enumerate((("left", red, "D &lt; 0"), ("right", teal, "D &gt; 0"))):
        l, r = map(Q, d["ratios"][k])
        y = 433 + 62 * j
        path(f"M{U(l)} {y} H{U(r)}", color, 9)
        for z in (l, r):
            path(f"M{U(z)} {y - 12}v24", color, 3)
        if not j:
            text(U(l), y + 40, title, 16, color, 700)
        else:
            text(U(r), y - 23, title, 16, color, 700, "end")
    text(677, 615, "Опорная пара в обоих опытах — TA6V и PtRh.", 17, ink, 600)
    path("M45 650H1155")
    text(
        45,
        691,
        "Все приборы используют одинаковые временные веса. При нулевом опорном сигнале отношение не определено.",
        17,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
