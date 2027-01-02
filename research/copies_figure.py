"""Illustrate the observer-dependent distance. Numerical drawing only."""

from html import escape
from math import log2, sqrt

K = 0.829949218


def distance(t):
    low, high = 0.0, 1.0
    for _ in range(55):
        r = (low + high) / 2
        if 3 * (r**4 - 1) + 2 * t * r * (1 + 3 * r**2) < 0:
            low = r
        else:
            high = r
    x = ((low + high) / 2) ** 2
    alt = 9 * x * (x * x + 6 * x + 1) / (1 + 3 * x) ** 2
    return sqrt(min(4 * t * t, alt) / (6 + 4 * t * t))


def figure():
    sea, blue, rust, ink, gray = "#077265", "#2958a0", "#b04321", "#162f41", "#546879"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="632" viewBox="0 0 1140 632" role="img" aria-labelledby="title desc">',
        '<title id="title">Минимальная относительная ошибка модели с одним полем</title>',
        '<desc id="desc">Кривая растёт от нуля до 56,10 процента, затем убывает. При равных амплитудах ошибка чуть выше 50 процентов. Следы степеней тензора постоянны.</desc>',
        '<rect width="1140" height="632" fill="#fbfcfa"/>',
        '<g font-family="Arial,Helvetica,sans-serif">',
    ]

    def label(x, y, s, size=18, color=ink, anchor="start", weight=400):
        out.append(
            f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-weight="{weight}" font-size="{size}" text-anchor="{anchor}">{escape(s)}</text>'
        )

    def line(x, y, u, v, color, width=1, dash="none"):
        out.append(
            f'<path d="M{x:.2f} {y:.2f}L{u:.2f} {v:.2f}" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}"/>'
        )

    def xy(t):
        return (415 + 80 * log2(t), 488 - 535 * distance(t))

    def point(x, y, c, r=6):
        out.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="white" stroke-width="2"/>'
        )

    label(40, 52, "Можно ли описать кривизну одним полем?", 36, weight=700)
    label(
        40,
        91,
        "В этой модели все следы степеней Q одинаковы при любом вкладе волны. Расстояние меняется.",
        20,
        gray,
    )
    label(42, 143, "Минимальная относительная ошибка", 20, weight=700)
    for i in range(0, 61, 10):
        y = 488 - 5.35 * i
        label(82, y + 6, f"{i}%", 16, gray, "end")
        line(95, y, 735, y, "#cbd9db" if i else ink)
    for i, name in enumerate(("1/16", "1/8", "1/4", "1/2", "1", "2", "4", "8", "16")):
        x = 95 + 80 * i
        line(x, 488, x, 494, ink)
        label(x, 517, name, 16, gray, "middle")
    label(416, 551, "Отношение амплитуд волны и фона   |n| / |d|", 19, ink, "middle")
    line(95, 220.5, 735, 220.5, rust, 1.8, "7 5")
    label(105, 210, "Допуск 50%", 16, rust)
    a = log2(K)
    for start, stop, color in ((-4, a, sea), (a, 4, blue)):
        pts = [xy(2 ** (start + (stop - start) * j / 180)) for j in range(181)]
        values = " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
        out.append(f'<polyline fill="none" stroke="{color}" stroke-width="4.5" points="{values}"/>')
    x, y = xy(K)
    line(x, y, x, 488, gray, 1, "2 5")
    point(x, y, ink, 7)
    line(x + 8, y - 4, x + 36, y - 24, ink)
    label(x + 44, y - 18, "56,10%", 20, weight=700)
    line(766, 130, 766, 538, "#cbd9db")
    label(799, 157, "Три системы отсчёта", 23, weight=700)
    label(799, 188, "Исходно |n| = |d|", 18, gray)
    for b, name, cy in ((0.5, "½", 234), (1, "1", 324), (2, "2", 414)):
        t = b * b
        x, y = xy(t)
        color = rust if distance(t) > 0.5 else sea
        point(x, y, color)
        value = f"{100 * distance(t):.2f}%".replace(".", ",")
        label(799, cy, f"b = {name}", 20, ink, weight=700)
        label(1099, cy, value, 25, color, "end", 700)
        label(799, cy + 29, "Модель исключена" if color == rust else "Модель допустима", 18, color)
    label(799, 502, "Максимум достигается", 18, gray)
    label(799, 529, "при |n| / |d| ≈ 0,82995", 19, ink, weight=700)
    label(
        40,
        601,
        "Норма Фробениуса в выбранной системе отсчёта. При преобразовании с параметром b волна даёт b²n.",
        18,
        gray,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])
