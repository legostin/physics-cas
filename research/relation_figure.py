"""Generate the study 027 figure from the archived decisions and exact bounds."""

import json
from fractions import Fraction as Q
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1] / "reports/relations"


def figure():
    data = json.loads((ROOT / "controls.json").read_text())
    mono = json.loads((ROOT / "monopole.json").read_text())
    law = "S1/2 T3"
    bound = mono["relations"]["envelope"][law]["desy070"]["tests"][0]["upper"]
    lo, hi = mono["input"]["relations"]["replications"]["desy070"][0][2:]
    point = data["analytic"][0]["desy"][1]
    ink, muted, blue, green, orange = "#162b43", "#466077", "#28529a", "#007569", "#b1391a"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="574" viewBox="0 0 1160 574" role="img">',
        "<title>Проверка 27 связей между формфакторами пиона</title>",
        "<desc>Число совместимых связей при двух параметризациях и сравнение верхней границы с полосой DESY для одного кандидата.</desc>",
        '<rect width="1160" height="574" fill="#f2f6fa"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, value, size=17, c=ink, bold=False, where="start"):
        out.append(
            f'<text x="{x}" y="{y}" text-anchor="{where}" fill="{c}" font-size="{size}" font-weight="{700 if bold else 400}">{escape(str(value))}</text>'
        )

    def rect(x, y, w, h, c, r=0):
        out.append(f'<rect x="{x}" y="{y}" width="{w:.2f}" height="{h}" fill="{c}" rx="{r}"/>')

    def num(v, k):
        return f"{float(Q(v)):.{k}f}".replace(".", ",")

    text(33, 47, "Какие связи выдерживают проверку?", 31, ink, True)
    text(34, 80, "Формфакторы пиона   /   27 гипотез из масштабирования и усреднения", 19, muted)
    rect(24, 107, 564, 404, "white", 15)
    rect(604, 107, 532, 404, "white", 15)
    text(48, 145, "Число совместимых гипотез", 22, ink, True)
    for i, (key, name, c) in enumerate(
        [("monopole", "Монополи", blue), ("conformal", "z-разложение", green)]
    ):
        x = 49 + i * 167
        rect(x, 168, 13, 13, c, 3)
        text(x + 21, 180, name, 17, c, True)
        for j, (k, label) in enumerate(
            [
                ("train", "Три значения A"),
                ("joint", "+ наклон A"),
                ("challenge", "+ точка 4/3"),
                ("both", "+ обе точки DESY"),
                ("dense", "+ плотная сетка A"),
            ]
        ):
            y = 210 + 58 * j
            if i == 0:
                text(48, y + 18, label)
            v = len(data["cases"][key][k])
            if v:
                rect(252, y + i * 19, v * 22, 13, c, 3)
            text(260 + v * 22, y + 13 + i * 19, v, 17, c, True)
    text(632, 145, "Проверка S1/2 T3 при Q² = 0,70 ГэВ²", 22, ink, True)
    text(632, 180, "Электромагнитный формфактор F", 17, muted)

    def x(v):
        return round(644 + 445 * (float(Q(v)) - 0.41) / 0.12, 2)

    text(633, 225, "Диапазон DESY", 17, green, True)
    text(1102, 225, num(lo, 4) + " – " + num(hi, 4), 17, green, True, "end")
    rect(x(lo), 240, x(hi) - x(lo), 129, "#d9f2eb")
    rect(x(lo), 240, 2, 129, green)
    rect(x(bound) - 2, 240, 2, 129, orange)
    rect(x("0.41"), 307, x(bound) - x("0.41"), 3, orange)
    out.append(f'<circle cx="{x(point)}" cy="308" r="7" fill="{orange}"/>')
    for i in range(41, 54, 2):
        u = Q(i, 100)
        rect(x(u), 366, 1, 7, muted)
        text(x(u), 392, num(u, 2), 15, muted, False, "middle")
    rect(x("0.41"), 368, 445, 1, muted)
    text(633, 431, "Верхняя граница для смеси", 17, orange, True)
    text(1102, 431, num(bound, 6), 18, orange, True, "end")
    text(633, 467, "Пример с двумя полюсами", 17, ink)
    text(1102, 467, num(point, 6), 18, ink, True, "end")
    text(
        30,
        549,
        "Границы зависят от допусков. Справа использована нижняя граница квадрата зарядового радиуса 0,431 фм².",
        16,
        muted,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])


if __name__ == "__main__":
    (ROOT / "comparison.svg").write_text(figure())
