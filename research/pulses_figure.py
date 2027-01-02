"""Compare two exact model classes using numerical representatives."""

from .pulses_numerics import bump, ray


def figure(results, metadata):
    table = metadata["shooting"]["rows"]
    z0, z1 = [float(table[i]["scale"]) for i in (0, -1)]
    n = 100
    curves = [
        ray(n, r, z, 0.0, 1.0, swap)[0]
        for r, z, swap in ((-1, z0, False), (-1, z0, True), (1, z1, False))
    ]
    stroke = "#153047"
    gray = "#526679"
    blue = "#1858a3"
    rust = "#b54920"
    teal = "#00776b"
    linecolor = "#dae1e7"
    svg = [
        f"""<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="732" viewBox="0 0 1100 732" role="img" aria-labelledby="title desc">
<title id="title">Два разных источника фокусировки с одинаковым выходом</title>
<desc id="desc">Поперечное отклонение двух лучей из одной точки и две компоненты приливной кривизны. В вакууме оси поочерёдно фокусируются и расходятся. При электромагнитном источнике они фокусируются вместе. Выходные отклонения и скорости совпадают.</desc>
<rect width="1100" height="732" fill="white"/>
<g font-family="Arial,Helvetica,sans-serif" fill="{stroke}">"""
    ]

    def label(x, y, s, sz=17, c=stroke, b=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{sz}" font-weight="{b}" text-anchor="{anchor}" fill="{c}">{s}</text>'
        )

    def line(x, y, u, v, color=linecolor, width=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}"/>')

    def dot(x, y, c):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="4.6" fill="{c}" stroke="white" stroke-width="1.5"/>'
        )

    def plot(left, values, color, y):
        points = " ".join(f"{left + 1.13 * i:.2f},{y(f):.2f}" for i, f in enumerate(values))
        svg.append(
            f'<polyline points="{points}" fill="none" stroke="{color}" stroke-width="3" stroke-linejoin="round"/>'
        )

    def top(v):
        return 310 - 62 * v

    def bottom(v):
        return 498 - 28 * v

    def legend(x, y, color, txt):
        line(x, y - 6, x + 28, y - 6, color, 3)
        label(x + 38, y, txt, 17, color, 600)

    label(39, 46, "Одинаковый выход при разной кривизне", 33, stroke, 700)
    label(
        40,
        84,
        "Два луча выходят из одной точки. Начальная поперечная скорость каждого равна 1 вдоль своей оси.",
        18,
        gray,
    )
    label(79, 134, "Вакуумная гравитационная волна", 22, stroke, 700)
    label(600, 134, "Электромагнитная волна", 22, stroke, 700)
    for left in (79, 600):
        for i in range(5):
            x = left + 113 * i
            line(x, 160, x, 310)
            line(x, 414, x, 582)
            label(x, 608, str(i), 16, gray, 400, "middle")
        for v in (0, 1, 2):
            y = top(v)
            label(left - 13, y + 5, str(v), 16, gray, 400, "end")
            line(left, y, left + 452, y)
        for v in (-3, 0, 3):
            y = bottom(v)
            label(left - 13, y + 5, str(v), 16, gray, 400, "end")
            line(left, y, left + 452, y, gray if v == 0 else linecolor)
        label(left, 389, "Приливные коэффициенты  p, q", 18, stroke, 600)
        label(left + 226, 635, "Аффинная координата u", 16, gray, 400, "middle")
    for i, color in enumerate((blue, rust, teal)):
        plot(79 if i < 2 else 600, [q[0] for q in curves[i]], color, top)
    for left, color in ((79, blue), (600, teal)):
        dot(left, 310, color)
        dot(left + 452, 310, color)
    legend(79, 343, blue, "По оси X")
    legend(263, 343, rust, "По оси Y")
    legend(600, 343, teal, "Обе оси совпадают")
    base = [bump(i / n) ** 2 for i in range(n)]
    vac = [(-1) ** j * z0 * v for j in range(4) for v in base] + [0.0]
    em = [z1 * v for v in base * 4] + [0.0]
    plot(79, vac, blue, bottom)
    plot(79, [-x for x in vac], rust, bottom)
    plot(600, em, teal, bottom)
    svg.append('<rect x="38" y="660" width="1024" height="51" rx="8" fill="#eef4f8"/>')
    label(
        550,
        693,
        "При u = 4 оба луча вернулись на ось. Поперечная скорость каждого равна −1.",
        20,
        stroke,
        600,
        "middle",
    )
    svg.append("</g></svg>\n")
    return "\n".join(svg)
