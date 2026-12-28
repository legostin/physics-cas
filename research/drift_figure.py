"""Visual comparison of trend restrictions and the worst certified margins."""

from fractions import Fraction as Q


def figure(results, metadata):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Какой линейный тренд требуется пяти моделям</title>',
        '<desc id="d">При общей калибровке допустим только интервал от 10 до 30, при разбросе до 10 единиц от 1 до 80. Границы открыты. Единица тренда равна десяти в степени минус 21 за сутки.</desc>',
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

    text(56, 49, "094    /    ФИЗИКА ЧАСОВ", 15, teal, 700)
    text(56, 97, "Пяти геометриям нужен положительный тренд", 34, ink, 700)
    text(
        56,
        136,
        "Необходимые границы для общего фона b, в 10⁻²¹ за сутки. Оба конца исключены.",
        19,
        grey,
    )
    X = lambda v: 336 + v * 9.5

    def circle(x, y, c):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="6" fill="#fbfcfa" stroke="{c}" stroke-width="3"/>'
        )

    for i in range(0, 81, 10):
        x = X(i)
        path(f"M{x} 174 V311", red if not i else line, 1.5)
        text(x, 338, str(i), 16, red if not i else grey, 500, "middle")
    for k, y, label in (
        ("allFive", 207, "Общий нулевой уровень"),
        ("calibrated", 286, "Разброс до 10 × 10⁻¹⁸"),
    ):
        a, b = (int(1000 * Q(t)) for t in results[k]["necessary_open_interval"])
        text(56, y + 6, label, 18, ink, 600)
        path(f"M{X(a)} {y} H{X(b)}", teal, 5)
        for v in (a, b):
            circle(X(v), y, teal)
            text(X(v), y - 14, str(v), 16, teal, 700, "middle")
    path("M56 373 H1144")
    text(56, 414, "Как исключили тренд за границами при общей калибровке", 23, ink, 700)
    text(56, 451, "Период сравнения", 16, grey)
    text(336, 451, "Нижняя граница", 16, grey)
    text(691, 451, "Верхняя граница", 16, grey)
    text(1140, 451, "Мин. запас", 16, grey, 400, "end")
    control = metadata["checks"]["allFive"]
    for i, t in enumerate(results["allFive"]["tests"]):
        y = 490 + i * 52
        a, b = (f"{float(Q(v)):g}".replace(".", ",") for v in t["band"]["period"])
        text(56, y + 5, f"{a}–{b} суток", 18, ink, 600)
        pair = control[2 * i : 2 * i + 2]
        for x, d in zip((336, 691), pair, strict=True):
            n = d["cells"]
            rect(x, y - 11, 235, 15, "#e3edeb")
            rect(x, y - 11, 235 * n / 280, 15, teal)
            text(x + 250, y + 4, str(n), 18, ink, 600)
        gap = min(Q(d["margin"]) for d in pair)
        text(
            1140,
            y + 5,
            ("&gt;" + f" {int(10000 * gap) / 10000:.4f}").replace(".", ","),
            18,
            teal,
            700,
            "end",
        )
    text(
        56,
        591,
        "Полосы показывают число частотных интервалов. Запас в 10⁻¹⁸ учитывает ошибку на всём интервале.",
        16,
        grey,
    )
    path("M56 618 H1144")
    text(
        56,
        656,
        "Условие проверки — попадание в допуск в каждый момент окна. Порог равен двум ошибкам.",
        17,
        ink,
        600,
    )
    text(
        56,
        687,
        "Это ограничение на выбранный класс моделей. Физическая природа тренда неизвестна.",
        17,
        grey,
    )
    return "\n".join(svg + ["</g></svg>", ""])
