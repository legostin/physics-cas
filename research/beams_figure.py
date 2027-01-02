"""A certified placement and direct integrations within one permitted gap."""

from fractions import Fraction as Q

from physics_cas.beams import check

from .beams_numerics import integrate, tune


def figure(results, metadata):
    plan = results["demo"]
    check(plan["witness"] == ["1/4", "5/8"])
    steps = 512
    row = metadata["integration"]["rows"][1]
    n, e = row["n"], float(row["epsilon"])
    a = tune(steps, n, e)[0]
    path = integrate(steps, n, e, a, True)["path"]
    check(0.13 < path[steps][0] < 0.14 and 3.91 < path[steps + 1][0] < 3.92)
    check(0.035 < max(abs(x - y) for _, x, y, *_ in path) < 0.04)
    ink = "#162e43"
    gray = "#506575"
    teal = "#067669"
    blue = "#205dad"
    red = "#ae4520"
    grid = "#d9e2e8"
    svg = [
        f"""<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="826" viewBox="0 0 1100 826" role="img" aria-labelledby="title desc">
<title id="title">Что пропустят пять дополнительных измерений</title>
<desc id="desc">К трём известным окнам добавлены пять моментов. Восемь открытых промежутков имеют одинаковую длину 3/8. Шесть непересекающихся участков доказывают оптимальность. Графики внутри первого пропуска показывают различие гравитационной и электромагнитной волн по отклонению одного луча от диагонали.</desc>
<rect width="1100" height="826" fill="white"/>
<g font-family="Arial,Helvetica,sans-serif" fill="{ink}">"""
    ]

    def label(x, y, s, sz=17, c=ink, b=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{sz}" font-weight="{b}" text-anchor="{anchor}" fill="{c}">{s}</text>'
        )

    def line(x, y, u, v, c=grid, w=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{c}" stroke-width="{w}"/>')

    def band(x, y, r, h, c, rad=4):
        svg.append(f'<rect x="{x}" y="{y}" width="{r - x}" height="{h}" rx="{rad}" fill="{c}"/>')

    def mapx(v):
        return float(72 + 240 * Q(v))

    def mid(x, y, s, sz=16, c=gray, b=400):
        label(x, y, s, sz, c, b, "middle")

    label(40, 46, "Что пропустят пять дополнительных измерений", 32, ink, 700)
    label(
        41,
        82,
        "Три зелёных окна уже наблюдаются непрерывно. Синим отмечены пять новых отсчётов.",
        19,
        gray,
    )
    band(72, 144, 1032, 24, "#e9eff3")
    for a, b in plan["input"]["windows"]:
        band(mapx(a), 144, mapx(b), 24, teal)
    for a, b in plan["missed"]:
        c = mapx(a)
        while c < mapx(b) - 1:
            band(c + 2, 144, c + 88, 24, "#fce2d3" if c == 132 else "#e9eff3")
            mid(c + 45, 162, "3/8", 16, red if c == 132 else gray, 600)
            c += 90
    for t in plan["selected"]:
        x = mapx(t)
        line(x, 132, x, 176, blue, 3)
        svg.append(f'<circle cx="{x}" cy="132" r="5" fill="{blue}"/>')
        mid(x, 118, t, 17, blue, 600)
    for i in (0, "1/4", 1, "3/2", 3, "13/4", 4):
        mid(mapx(i), 196, i)
    label(40, 247, "Почему самый длинный пропуск нельзя сократить", 22, ink, 700)
    for a, b in plan["input"]["windows"]:
        band(mapx(a), 273, mapx(b), 25, "#cce8e3")
    for j, (l, r) in enumerate(plan["packing"]):
        x, y = mapx(l), mapx(r)
        band(x + 2, 273, y - 2, 25, red)
        mid((x + y) / 2, 291, j + 1, 16, "white", 600)
    line(mapx("13/4"), 286, mapx(4), 286, gray)
    label(
        41,
        337,
        "Есть шесть непересекающихся открытых интервалов длины 3/8. Пять точек заденут максимум пять.",
        18,
        gray,
    )
    line(40, 365, 1060, 365)
    label(40, 408, "Внутри первого пропуска", 26, ink, 700)
    label(
        41,
        442,
        "Один нейтральный луч входит с X = Y = 1 и нулевой поперечной скоростью. Измеряем X − Y.",
        18,
        gray,
    )
    for x, c, txt in [(41, red, "Гравитационная волна"), (372, teal, "Электромагнитная волна")]:
        line(x, 473, x + 30, 473, c, 3)
        label(x + 40, 479, txt, 17, c, 600)
    label(1054, 479, "n = 37     ε = 1/16", 17, gray, 400, "end")
    for left, lo, hi, ticks, points in (
        (90, 0, 0.14, [0, 0.035, 0.07, 0.105, 0.14], path[: steps + 1]),
        (616, 3.91, 4, [3.91, 3.94, 3.97, 4], path[steps + 1 :]),
    ):

        def axis(t, start=left, l=lo, r=hi):
            return start + 430 * (t - l) / (r - l)

        for x in ticks:
            line(axis(x), 513, axis(x), 693)
            mid(axis(x), 720, str(x).replace(".", ","))
        for v in (-0.04, 0, 0.04):
            y = 603 - 2250 * v
            label(
                left - 11, y + 5, str(v).replace("-", "−").replace(".", ","), 16, gray, 400, "end"
            )
            line(left, y, left + 430, y)
        line(left, 603, left + 430, 603, teal, 3)
        pt = " ".join(f"{axis(u):.2f},{603 - 2250 * (x - y):.2f}" for u, x, y, *_ in points)
        svg.append(
            f'<polyline points="{pt}" fill="none" stroke="{red}" stroke-width="3.2" stroke-linejoin="round"/>'
        )
        mid(left + 215, 750, "Начало волны" if left == 90 else "Конец волны", 17, ink, 600)
    mid(
        550,
        796,
        "По горизонтали — время внутри пропуска, растянутое до [0, 4]. Показаны два края. Между ними X − Y = 0.",
        16,
    )
    svg.append("</g></svg>\n")
    return "\n".join(svg)
