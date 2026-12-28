"""Two exact searches, with distinct symbols for the three physical outcomes."""


def figure(checks):
    ink, sub, line, rust, blue, green = (
        "#152f40",
        "#485e71",
        "#d6dfe4",
        "#a44422",
        "#425993",
        "#006960",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 720" width="1200" height="720" role="img" aria-labelledby="t d">',
        '<title id="t">Одна шкала вакуумной энергии и два поля</title>',
        '<desc id="d">При минимальном числе секторов все 35 групп исключены. При сокращении до третьей степени и бюджете в десять секторов две группы на каждый знак связи проходят проверку кривизны.</desc>',
        '<rect width="1200" height="720" fill="#fcfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def label(x, y, s, size=17, c=ink, w=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{w}" text-anchor="{anchor}">{s}</text>'
        )

    def rule(x, y, x2, y2):
        svg.append(f'<path d="M{x} {y}L{x2} {y2}" stroke="{line}"/>')

    def dot(x, y, k):
        if k == "saddle":
            svg.append(
                f'<path d="M{x - 7} {y - 7}l14 14m0 -14l-14 14" stroke="{rust}" stroke-width="4"/>'
            )
        elif k == "clock":
            svg.append(f'<rect x="{x - 7}" y="{y - 7}" width="14" height="14" fill="{blue}"/>')
        else:
            assert k == "passes"
            svg.append(f'<circle cx="{x}" cy="{y}" r="8" fill="{green}"/>')

    label(42, 56, "Какие схемы выдерживают проверку?", 32, ink, 700)
    for x, k, t in (
        (54, "saddle", "Седло"),
        (235, "clock", "Недостаточная кривизна сигнала"),
        (695, "passes", "Проходит необходимый тест"),
    ):
        dot(x, 101, k)
        label(x + 22, 107, t, 18, sub)
    rule(42, 137, 1158, 137)
    rule(615, 162, 615, 601)
    label(42, 184, "Минимум секторов для каждой степени", 21, ink, 700)
    label(42, 215, "35 групп   ·   0 &lt; λ ≤ 0,01   ·   5 ≤ |D| ≤ 7", 16, sub)
    for x, s in [(42, "Степень"), (145, "Секторы"), (267, "Один знак на группу")]:
        label(x, 262, s, 15, sub, 600)
    for j, row in enumerate(checks["frontier"]):
        y = 292 + j * 32
        rule(42, y - 15, 574, y - 15)
        label(77, y + 6, row["degree"], 17, ink, 500, "middle")
        label(183, y + 6, row["copies"], 17, ink, 500, "middle")
        for i in range(row["count"]):
            dot(276 + 34 * i, y + 1, "saddle" if i < row["tests"]["saddle"] else "clock")
    label(652, 184, "Сокращение до третьей степени", 21, ink, 700)
    label(652, 215, "До 10 секторов   ·   0 &lt; λ ≤ 0,005", 16, sub)
    label(652, 262, "Группа сдвигов", 15, sub, 600)
    for x, v in ((912, "−7 ≤ D ≤ −5"), (1082, "5 ≤ D ≤ 7")):
        label(x, 262, v, 15, sub, 600, "middle")
    for j, (a, b) in enumerate(
        zip(checks["decisions"]["scan"], checks["decisions"]["flip"], strict=True)
    ):
        y = 294 + j * 36
        rule(652, y - 17, 1158, y - 17)
        label(652, y + 6, str(a["scheme"]), 17)
        dot(912, y + 1, a["test"])
        dot(1082, y + 1, b["test"])
    rule(42, 622, 1158, 622)
    label(42, 657, "У прошедших схем одна частота более чем в 64 раза выше другой.", 20, green, 700)
    label(
        42,
        692,
        "Проверка использует три окна E3/Sr, две гармонические моды и до 1% локальной плотности энергии.",
        17,
        sub,
    )
    return "\n".join(svg + ["</g></svg>", ""])
