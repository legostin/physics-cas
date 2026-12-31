"""The exact cone partition and search path of the frontier bound."""

from fractions import Fraction as Q


def figure(results, metadata):
    demo = results["demo"]
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Как возникает граница 104</title>',
        '<desc id="d">Разбиение треугольника H, P, z на три области для доказательства нижней границы. Вспомогательная предельная точка лежит на общей границе областей и не является минимумом.</desc>',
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

    text(
        55,
        45,
        "PHYSICS CAS  /  114  ·  ДВА КУБИЧЕСКИХ ОГРАНИЧЕНИЯ",
        15,
        teal,
        700,
    )
    text(53, 92, "Почему в положительном минимуме 104 V &lt; 𝒟", 34, ink, 700)
    path("M55 116H1145")
    text(55, 151, "Три области доказательства", 22, ink, 700)
    text(55, 181, "Сечение H + P + z = 1. Запас r ≥ 0 произволен.", 17, grey)
    path("M634 139V581")
    A, B, C, M, T = (85, 518), (320, 229), (555, 518), (179, 518), (437.5, 373.5)
    for i, (points, c, fg, x, y) in enumerate(
        (
            ((A, B, M), "#cae7e0", teal, 176, 441),
            ((M, B, T), "#e4ecf2", ink, 313, 378),
            ((M, T, C), "#f8dfcc", red, 400, 466),
        ),
        1,
    ):
        pairs = " ".join(f"{x},{y}" for x, y in points)
        svg.append(f'<polygon points="{pairs}" fill="{c}" stroke="{ink}" stroke-width="1.5"/>')
        svg.append(f'<circle cx="{x}" cy="{y}" r="17" fill="{fg}"/>')
        text(x, y + 6, str(i), 17, "white", 700, "middle")
    for x, y, s in [(64, 535, "H"), (320, 215, "P"), (576, 535, "z")]:
        text(x, y, s, 18, ink, 700, "middle")
    svg.append(f'<circle cx="179" cy="518" r="7" fill="{ink}" stroke="white" stroke-width="2"/>')
    path("M179 526v14h17", ink, 1.5)
    text(204, 546, "(4, 0, 1) / 5", 16, ink, 700)
    text(55, 581, "В областях 1 и 2 достаточно F1 ≥ 0. В области 3 — F1 + 2F2 ≥ 0.", 16, grey)
    text(672, 151, "Поиск коэффициента n", 22, ink, 700)
    text(672, 181, "Проверяем D / E &gt; n только для двух неравенств.", 17, grey)
    text(672, 219, "ШАГ", 13, grey, 700)
    text(790, 219, "n", 15, grey, 700, "end")
    text(829, 219, "РЕЗУЛЬТАТ", 13, grey, 700)
    for i, row in enumerate(demo["trace"]):
        y = 252 + 35 * i
        start = i + 1 == len(demo["trace"])
        if start:
            rect(660, y - 23, 485, 33, "#d6eee7")
        else:
            path(f"M662 {y - 24}H1145")
        val = format(float(Q(row["factor"])), ".1f").removesuffix(".0").replace(".", ",")
        yes = row["status"] == "proved"
        text(672, y, f"{i + 1:02d}", 15, grey, 500)
        text(790, y, val, 18, ink, 700, "end")
        text(
            829,
            y,
            "Доказано, грань точна" if start else "Доказано" if yes else "Найден контрпример",
            17,
            teal if yes else red,
            700 if start else 500,
        )
    rect(54, 612, 1091, 79, "#e9f0f1")
    text(
        73,
        643,
        "Точность доказана для пары неравенств. Предельная точка не задаёт физический минимум.",
        18,
        ink,
        700,
    )
    text(
        73,
        672,
        "На пути к ней D / E = 104 + 56t при t &gt; 0, но Z = −3t противоречит уравнениям стационарности.",
        17,
        ink,
    )
    return "\n".join(svg + ["</g></svg>", ""])
