"""Comparison of all stationary offsets at two scales for one group."""

from itertools import product


def figure(results, audit):
    ink, grey, teal, _red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="892" viewBox="0 0 1200 892" role="img" aria-labelledby="t d">',
        '<title id="t">Когда башня мод даёт обе массы</title>',
        '<desc id="d">У шестнадцати геометрий по четыре стационарных класса фаз. Девять проходят необходимое условие при малом масштабе и пять при большем.</desc>',
        '<rect width="1200" height="892" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{s}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    colors = {"passes": teal, "clock": "#965600", "saddle": "#dce4ec", "maximum": "#526585"}
    marks = {"passes": "✓", "clock": "Ч", "saddle": "С", "maximum": "М"}
    text(45, 52, "Когда квантовая поправка даёт обе массы", 32, ink, 700)
    text(
        46,
        86,
        "Группа [10, 1, 4]   ·   16 геометрий   ·   4 стационарных класса фаз в каждой   ·   избыток бозонных мод",
        17,
        grey,
    )
    path("M45 111H1155")
    src = results["findscan0"]
    end = results["edge"]

    def mark(x, y, status, w=67):
        rect(x - w / 2, y - 13, w, 26, colors[status])
        text(x, y + 6, marks[status], 17, ink if status == "saddle" else "#fff", 700, "middle")

    for x, k, title in [
        (60, "passes", "Проходит тест"),
        (325, "clock", "Минимум, отказ по часам"),
        (678, "saddle", "Седло"),
        (871, "maximum", "Максимум"),
    ]:
        mark(x, 146, k, 27)
        text(x + 24, 152, title, 17)
    grids = [(475, src, "0 &lt; λ ≤ 0,0002"), (838, end, "λ = 0,005")]
    for x, r, title in grids:
        text(x + 132, 200, title, 20, ink, 700, "middle")
        for i, pair in enumerate(("++", "+−", "−+", "−−")):
            text(x + 23 + i * 75, 233, pair, 17, grey, 700, "middle")
        text(
            x + 132,
            797,
            "Проходят " + str(r["counts"]["passes"]) + " из 64",
            18,
            teal,
            700,
            "middle",
        )
    text(46, 231, "Всего", 16, grey, 600)
    text(138, 231, "Орбиты", 16, grey, 600)
    text(270, 231, "Две волны", 16, grey, 600)
    path("M45 245H1155")
    rows = sorted(
        (a for a in src["rows"] if a["id"][-2:] == [1, 1]),
        key=lambda t: (t["dimension"], len(t["orbit"]), t["id"]),
    )
    for i, a in enumerate(rows):
        y = 266 + i * 32
        orbit = a["orbit"]
        if i % 2 == 1:
            rect(45, y - 15, 390, 30, "#ecf1f4")
        text(69, y + 6, a["dimension"], 17, ink, 600, "middle")
        group = (
            " + ".join(map(str, orbit))
            if len(orbit) == 2
            else "[" + ", ".join(map(str, orbit)) + "]"
        )
        text(138, y + 6, group, 17)
        waves = "   ".join("(" + ", ".join(map(str, w)) + ")" for w in a["waves"]).replace("-", "−")
        text(270, y + 6, waves, 17)
        for x, r, _ in grids:
            for j, signs in enumerate(product((1, -1), repeat=2)):
                z = next(t for t in r["rows"] if t["id"] == a["id"][:-2] + list(signs))
                mark(x + 23 + 75 * j, y, z["verdict"])
    path("M45 816H1155")
    text(
        46,
        846,
        "Волны указаны в координатах U и V. Знаки задают сдвиги по базису двойственной решётки фаз.",
        16,
        grey,
    )
    text(
        46,
        873,
        "Проверены минимум и необходимая иерархия масс для малых колебаний. Подгонка траекторий сюда не входит.",
        16,
        grey,
    )
    return "\n".join([*svg, "</g></svg>", ""])
