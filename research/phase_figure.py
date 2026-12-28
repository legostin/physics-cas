"""Frequency-phase subdivision and a comparison with the every-instant rule."""

from fractions import Fraction as Q

from .phase_audit import box_at


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Как усреднение меняет ограничение на тренд</title>',
        '<desc id="d">Сравнение трёх интервалов наклона. Ниже приведено разбиение частот и начальных фаз в полосе периодов от 11 до 90 суток при проверке нижнего предела с разными калибровками.</desc>',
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

    text(56, 49, "095    /    ОПТИЧЕСКИЕ ЧАСЫ", 15, teal, 700)
    text(56, 95, "Положительный тренд нужен и после усреднения", 32, ink, 700)
    text(56, 133, "Необходимые границы наклона в 10⁻²¹ за сутки. Концы не входят.", 18, grey)

    def X(v):
        return 478 + float(v) * 10.4

    for i in range(0, 61, 10):
        x = X(i)
        path(f"M{x} 156 V314", red if not i else line, 1)
        text(x, 338, str(i), 16, red if not i else grey, 500, "middle")

    def slope(k):
        return Q(next(iter(results[k]["strict"].values()))) * 1000

    lo, hi = (1000 * Q(s) for s in results["allFive"]["necessary_open_interval"])
    items = [
        ("Каждый момент, общая калибровка", lo, hi),
        ("Среднее, общая калибровка", slope("common"), slope("tighter")),
        ("Среднее, сдвиги до 10⁻¹⁸", slope("lower"), slope("upper")),
    ]
    for i, (label, a, b) in enumerate(items):
        y = 184 + i * 55
        c = grey if i == 0 else teal
        text(56, y + 6, label, 17, ink, 600)
        path(f"M{X(a)} {y} H{X(b)}", c, 4)
        for v in (a, b):
            x = X(v)
            svg.append(
                f'<circle cx="{x}" cy="{y}" r="5" fill="#fbfcfa" stroke="{c}" stroke-width="3"/>'
            )
            text(x, y - 12, f"{float(v):g}".replace(".", ","), 16, c, 700, "middle")
    path("M56 362 H1144")
    z = results["lower"]
    t = z["tests"][1]
    meta = metadata["checks"]["lower"][1]
    text(56, 406, "Где проверен нижний предел при разных калибровках", 23, ink, 700)
    text(
        56,
        437,
        "Периоды от 11 до 90 суток. По вертикали — начальная фаза в долях оборота.",
        17,
        grey,
    )
    domain = tuple(1 / Q(v) for v in reversed(t["band"]["period"]))
    f0, f1 = domain

    def column(f):
        return 95 + 706 * float((f - f0) / (f1 - f0))

    for p, pairs in t["cells"]:
        a, b, c, d = box_at(domain, p, Q(z["input"]["pivot"]))
        x, y = column(a), 640 - 165 * float(d)
        w, h = column(b) - x, 165 * float(d - c)
        col = teal if len(pairs) == 2 else "#a7d4ce"
        svg.append(
            f'<rect x="{x:.4f}" y="{y:.4f}" width="{w:.4f}" height="{h:.4f}" fill="{col}" stroke="#ffffff" stroke-width=".42"/>'
        )
    for a in (0, 0.5, 1):
        text(82, 646 - 165 * a, str(a).replace(".", ","), 15, grey, 400, "end")
    for v in (f0, Q(1, 40), Q(1, 25), Q(1, 18), Q(1, 14), f1):
        text(column(v), 665, f"{float(v):.3f}".replace(".", ","), 14, grey, 400, "middle")
    text(448, 693, "Частота в циклах за сутки", 15, grey, 400, "middle")
    text(845, 495, f"{meta['boxes']} прямоугольника", 21, ink, 700)
    for i, (a, c, label) in enumerate(
        (
            (meta["boxes"] - meta["pairs"], "#a7d4ce", "одна пара границ"),
            (meta["pairs"], teal, "две пары границ"),
        )
    ):
        y = 535 + i * 35
        rect(845, y - 14, 16, 16, c)
        text(875, y, f"{a}  ·  {label}", 16, grey)
    text(845, 616, "Каждый исключён целиком", 16, ink, 600)
    text(845, 644, "при наклоне ≤ 1.", 16, ink, 600)
    return "\n".join(svg + ["</g></svg>", ""])
