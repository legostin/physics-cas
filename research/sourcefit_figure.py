"""Plot the exact degeneracy and separate projections of two synthetic experiments."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA
from .sourcefit_controls import extent


def draw(results, ratios):
    ideal = results["ideal"]["inverse"]["ranges"]
    goal = "optical"
    product = "optical@solar"
    e0, e1 = extent(ideal[goal])
    p = Q(10**6) * extent(ideal[product])[0]
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1160 830" width="1160" height="830">',
        "<title>Почему уточнение произведения почти не меняет прогноз часов</title>",
        (
            "<desc>Семь точных синтетических измерений оставляют целую кривую допустимых пар. "
            "При уточнении Ti−TA6V сокращается интервал произведения.</desc>"
        ),
        f'<rect width="1160" height="830" fill="{PAPER}"/>',
        '<g font-family="Helvetica Neue, Arial, sans-serif">',
    ]

    def fmt(v, n):
        return f"{float(v):.{n}f}".replace(".", ",")

    def label(x, y, text, size=19, fill=INK, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{fill}" '
            f'font-weight="{weight}" text-anchor="{anchor}">{text}</text>'
        )

    def line(x, y, u, v, color=GRID, width=1):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{color}" stroke-width="{width}"/>'
        )

    def xp(e):
        return 128 + (float(e) - 1.395) * 4190

    def yp(d):
        return 139 + (1.09 - float(d)) * 1790

    label(52, 43, "PHYSICS CAS    /    067", 16, SEA, 700)
    label(1108, 43, "СИНТЕТИЧЕСКИЙ ОПЫТ", 16, SEA, 700, "end")
    label(52, 91, "Семь точных показаний оставляют целую кривую решений", 33, INK, 700)
    label(52, 128, "Поправка к заряду Солнца,  δ × 10⁶", 18, MUTE)
    for j in range(92, 109, 4):
        y = yp(j / 100)
        line(128, y, 1050, y)
        label(108, y + 6, fmt(j / 100, 2), 17, MUTE, anchor="end")
    for j in range(140, 161, 5):
        x = xp(j / 100)
        line(x, yp(1.08), x, yp(0.92))
        label(x, 484, fmt(j / 100, 2), 17, MUTE, anchor="middle")
    label(586, 516, "Оптический отклик E", 19, MUTE, anchor="middle")
    path = []
    for i in range(201):
        e = e0 + (e1 - e0) * i / 200
        path.append(f"{xp(e):.2f} {yp(p / e):.2f}")
    svg.append(f'<path d="M{" L".join(path)}" fill="none" stroke="{SEA}" stroke-width="4"/>')
    for e in [e0, p, e1]:
        color = SEA if e != p else RED
        svg.append(f'<circle cx="{xp(e):.2f}" cy="{yp(p / e):.2f}" r="7" fill="{color}"/>')
    label(xp(e0) + 38, yp(p / e0) + 4, "t = −1", 19, SEA, 600)
    label(xp(e1) - 16, yp(p / e1) + 21, "t = +1", 19, SEA, 600, "end")
    label(xp(p) + 20, yp(1) - 14, "Заложенная модель", 19, RED, 600)
    svg.append(f'<rect x="171" y="341" width="537" height="82" fill="{PAPER}"/>')
    label(190, 377, "δ × E × 10⁶ = " + fmt(p, 8) + "…", 24, SEA, 600)
    label(190, 407, "Модель меняется вдоль кривой, показания сохраняются.", 17, MUTE)
    line(52, 548, 1108, 548)
    label(52, 589, "Что даёт повтор Ti−TA6V при исходных погрешностях", 27, INK, 700)
    gray = "#94aab8"
    line(54, 625, 89, 625, gray, 7)
    label(103, 631, "Исходный интервал", 18, MUTE)
    line(326, 625, 361, 625, SEA, 7)
    label(374, 631, "После повтора", 18, SEA)
    label(1108, 631, "Сужение", 17, MUTE, anchor="end")
    for j, k in enumerate([goal, product]):
        y = 679 + j * 80
        label(53, y + 8, "E" if j == 0 else "δ × E × 10⁶", 22, INK, 600)
        for name, dy, col in [("survey", -8, gray), ("chosen", 8, SEA)]:
            a, b = extent(results[name]["intervals"]["outer"][k])
            m = 1 if j == 0 else 10**6
            left, right = (206 + (float(x * m) - 1.39) * 3140 for x in (a, b))
            line(left, y + dy, right, y + dy, col, 8)
            for x in (left, right):
                line(x, y + dy - 6, x, y + dy + 6, col, 2)
        label(1107, y + 8, "× " + fmt(Q(ratios[k]), 5 if j == 0 else 2), 25, SEA, 600, "end")
    label(
        52,
        805,
        "Ширины внешних оценок. Коэффициент t описывает общую погрешность ядерной модели.",
        17,
        MUTE,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    data = json.loads((folder / "sourcefit.json").read_text())["results"]
    risks = json.loads((folder / "controls.json").read_text())["ratios"]
    (folder / "product.svg").write_text(draw(data, risks))
