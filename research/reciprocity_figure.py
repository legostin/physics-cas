"""Show the actual source weights and the independent response that erases the test."""

from fractions import Fraction as Q


def figure(results, extra):
    ink, quiet, green, rust, blue, line = (
        "#142f48",
        "#496375",
        "#06745e",
        "#b64428",
        "#365d9a",
        "#d3dfdc",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1184" height="655" viewBox="0 0 1184 655" role="img" aria-labelledby="title desc">',
        '<title id="title">Как связать сигнал часов со свободным падением</title>',
        '<desc id="desc">Слева веса четырёх сравнений в двух полях тяготения. Справа границы для двух и трёх источников с различным набором откликов.</desc>',
        '<rect width="1184" height="655" fill="#f8f9f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def text(x, y, t, size=15, c=ink, w=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{w}" text-anchor="{a}">{t}</text>'
        )

    def rule(x, y, u, v, c=line, width=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{c}" stroke-width="{width}"/>')

    def box(x, y, w, h, c):
        svg.append(f'<rect x="{x:.3f}" y="{y}" width="{w:.3f}" height="{h}" rx="2" fill="{c}"/>')

    text(35, 37, "074    /    ДВЕ МОДЫ    •    ПРОВЕРКА ВЗАИМНОСТИ", 16, green, 700)
    text(35, 82, "Что должно измениться вместе с показаниями часов?", 31, ink, 700)
    text(
        35,
        115,
        "Рассматриваем одну и ту же частотную компоненту. Силу от каждого источника нормируем на его собственное притяжение.",
        16,
        quiet,
    )
    rule(35, 141, 1149, 141)
    rule(568, 173, 568, 537)
    text(35, 183, "Четыре нужных сравнения", 22, ink, 700)
    text(35, 211, "Веса при общей ядерной поправке +10%", 15, quiet)
    text(35, 248, "Источник", 14, quiet)
    text(143, 248, "Материалы", 14, quiet)
    text(364, 248, "0", 14, quiet, 400, "middle")
    rule(364, 258, 364, 468)
    for i, (name, val) in enumerate(sorted(extra["closure"]["normalized"].items())):
        src, k = name.split("__")
        v = float(Q(val))
        y = 289 + 49 * i
        if i == 2:
            rule(35, y - 28, 535, y - 28)
        text(35, y, "Земля" if src == "Earth" else "Солнце", 16, ink, 600)
        text(143, y, k.replace("_", " − "), 16)
        c = green if v > 0 else rust
        box(364 + min(v, 0) * 390, y - 15, abs(v) * 390, 20, c)
        text(543, y, f"{v:+.3f}".replace(".", ",").replace("-", "−"), 15, c, 600, "end")
    text(35, 499, "Так устраняется вклад дополнительных полей", 16, ink, 600)
    text(35, 522, "с произвольным симметричным откликом.", 16, ink, 600)
    text(597, 183, "Сила самого заметного сигнала", 22, ink, 700)
    text(597, 211, "Нижняя граница в тысячных долях амплитуды δα/α", 15, quiet)
    text(597, 248, "Отношение КХД / α", 14, quiet)
    text(807, 248, "0", 14, quiet, 400, "middle")
    rule(807, 259, 807, 459)
    for i, (name, label) in enumerate(
        [
            ("mixPPP", "5 … 7"),
            ("mixPPN", "−7 … −5"),
            ("mixPNP", "8,93 … 13,46"),
            ("mixPNN", "−13,46 … −8,93"),
        ]
    ):
        y = 279 + 49 * i
        text(597, y + 8, label, 16)
        for j, (k, c) in enumerate((("survey", green), ("third", blue))):
            v = float(Q(results[k]["hypotheses"][name]["lower"])) * 1000
            w = 240 * v
            box(807, y - 12 + j * 17, w, 13, c)
            text(814 + w, y + j * 17, f"{v:.3f}".replace(".", ","), 14, c, 600)
    for j, (t, c) in enumerate(
        [("КХД и α, Земля и Солнце", green), ("Плюс масса электрона и третий источник из Be", blue)]
    ):
        box(598, 481 + 26 * j, 18, 12, c)
        text(627, 493 + 26 * j, t, 15, c, 600)
    rule(35, 555, 1149, 555)
    text(
        35,
        589,
        "При свободном отклике массы электрона два источника допускают нулевой сигнал во всех четырёх семействах.",
        16,
        ink,
        600,
    )
    text(
        35,
        619,
        "Третий источник восстанавливает различимость при равной точности. Осуществимость такой точности в лаборатории остаётся открытой.",
        15,
        quiet,
    )
    return "\n".join([*svg, "</g></svg>", ""])
