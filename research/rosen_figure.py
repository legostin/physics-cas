"""A deterministic two-panel illustration. All certificate checks run separately."""

from itertools import combinations
from math import cos, pi, sin


def figure(results, metadata):
    z = metadata["demo"]
    spec = results["demo"]
    colors = ["#1552ad", "#b24a0d", "#087a6d"]
    left, width = 81, 700
    stop = left + width
    s0 = float(z["s_over_pi"][0])
    pin = left + 2 * s0 * width
    ink = "#172d42"
    gray = "#4e6276"
    accent = "#8d2a78"
    paper = "#fafafa"
    out = [
        f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1110 750" width="1110" height="750" role="img" aria-labelledby="title desc">
<title id="title">Три волны с одинаковым переносом через слой</title>
<desc id="desc">Сверху показана нормированная кривизна вдоль траектории. Внизу — минимальное расстояние между парами показаний. Максимум в первой половине слоя достигается около 0,13431 π. Во второй повторяется зеркально.</desc>
<rect width="1110" height="750" fill="{paper}"/>
<g font-family="Arial, Helvetica, sans-serif" fill="{ink}">"""
    ]

    def label(x, y, string, size=17, color=ink, weight=400, anchor="start"):
        out.append(
            f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" font-size="{size}" fill="{color}" font-weight="{weight}">{string}</text>'
        )

    def line(x1, y1, x2, y2, color="#d7dfe6", stroke=1, dashes="none"):
        out.append(
            f'<path d="M{x1:.2f},{y1:.2f} L{x2:.2f},{y2:.2f}" fill="none" stroke="{color}" stroke-width="{stroke}" stroke-dasharray="{dashes}"/>'
        )

    def dot(x, y, color):
        out.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5.1" stroke="white" stroke-width="1.7" fill="{color}"/>'
        )

    def curve(ts, vs, scale, color):
        path = " ".join(
            f"{left + 2 * width * t:.2f},{scale(y):.2f}" for t, y in zip(ts, vs, strict=True)
        )
        out.append(
            f'<polyline fill="none" stroke="{color}" stroke-linejoin="round" stroke-width="3.2" points="{path}"/>'
        )

    def y1(y):
        return 401 - 245 * y

    def y2(y):
        return 650 - 460 * y

    def num(x, d=1):
        return f"{x:.{d}f}".replace(".", ",")

    label(39, 42, "Три волны с одинаковым переносом через слой", 30, ink, 700)
    label(
        40,
        77,
        "На выходе совпадают положения, скорости и время пролёта. Внутри кривизна различается.",
        19,
        gray,
    )
    label(left, 121, "Показание датчика  ·  Rₛₛ / 2", 20, ink, 700)
    label(left, 473, "Минимальный зазор между показаниями", 20, ink, 700)
    for j in range(6):
        x = left + j * width / 5
        line(x, 156, x, 401)
        line(x, 494, x, 650)
        label(x, 678, num(j / 10), 16, gray, anchor="middle")
        v = j / 5
        line(left, y1(v), stop, y1(v))
        label(left - 12, y1(v) + 6, num(v), 16, gray, anchor="end")
    for j in range(4):
        y = y2(j / 10)
        line(left, y, stop, y)
        label(left - 12, y + 6, num(j / 10), 16, gray, anchor="end")
    line(left, y2(0.3), stop, y2(0.3), gray, 1.5, "4 5")
    for a, b in [(134, 402), (484, 650)]:
        line(pin, a, pin, b, accent, 1.6, "6 4")
    ts = sorted([j / 1200 for j in range(601)] + [s0])
    table = []
    for n in spec["orders"]:
        row = [1 - (n * cos(n * pi * t) * sin(n * pi * t) ** 3) ** 2 for t in ts]
        table.append(row)
    for i in (2, 1, 0):
        curve(ts, table[i], y1, colors[i])
    for color, v in zip(colors, z["readings"], strict=True):
        dot(pin, y1(float(v)), color)
    curve(
        ts,
        [min(abs(u - v) for u, v in combinations(row, 2)) for row in zip(*table, strict=True)],
        y2,
        accent,
    )
    dot(pin, y2(float(z["gap"])), accent)
    line(807, 107, 807, 670)
    label(834, 122, "В точке измерения", 19, ink, 700)
    label(834, 160, "s / π ≈ " + num(s0, 6), 21, accent, 700)
    for i, color in enumerate(colors):
        y = 215 + i * 48
        line(837, y - 6, 865, y - 6, color, 4)
        label(876, y, f"n = {i + 1}", 18, color, 700)
        label(1063, y, num(float(z["readings"][i]), 6), 19, ink, anchor="end")
    label(834, 362, "Два соседних зазора", 17, gray)
    label(834, 387, "здесь равны.", 17, gray)
    label(834, 473, "Наибольший зазор", 19, ink, 700)
    label(834, 517, "≈ " + num(float(z["gap"]), 8), 27, accent, 700)
    label(834, 566, "Допустимая ошибка", 17, gray)
    label(834, 593, "строго меньше половины", 17, gray)
    label(834, 620, "этого зазора.", 17, gray)
    label(834, 662, "Пунктир на уровне 0,30", 16, gray)
    label(
        left,
        721,
        "Оптическое время s / π. Вторая половина слоя зеркально повторяет первую.",
        17,
        gray,
    )
    out.append("</g></svg>\n")
    return "\n".join(out)
