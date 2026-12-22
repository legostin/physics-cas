"""Study 043. Draw both profiles and sample the independent boundary solution."""

import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file
from research.scatter_inputs import physical


def chart(path):
    report = json.loads((path / "contrast.json").read_text())
    stress = report["stress"]["m00"]
    a = tuple(map(Q, report["models"]["m00"]["impedances"]))
    b = tuple(map(Q, stress["reversed"]))
    assert stress["status"] == "overlap_everywhere"
    assert stress["experiment"]["selected"] == ["test2_2"]
    assert Q(stress["experiment"]["margin"]) > Q(1, 3)
    assert [v / u for u, v in zip(a, b)] == [1] * 8 + [25, 25] + [1] * 8
    navy, teal, rust, gray, grid = "#122e45", "#006f62", "#ad441e", "#425d72", "#c8d4dc"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Как различить два профиля из шестнадцати слоёв</title>',
        '<desc id="desc">Внутренние слои 8 и 9 отличаются в 25 раз. При пропускании половины мощности ошибки могут скрыть разницу во всём спектре. При пропускании 90 процентов достаточно одной пробы при x равном нулю.</desc>',
        '<rect width="1200" height="790" fill="#f8fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=20, color=navy, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" fill="{color}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}"/>')

    def curve(pts, color, width):
        svg.append(
            f'<polyline points="{" ".join(f"{x:.2f},{y:.2f}" for x, y in pts)}" stroke="{color}" stroke-width="{width}" fill="none" stroke-linejoin="round"/>'
        )

    text(53, 48, "PHYSICS CAS     /     043     ·     ОБРАТНОЕ РАССЕЯНИЕ", 17, teal, True)
    text(50, 106, "Как увидеть разницу в глубине среды", 43, navy, True)
    text(
        53,
        151,
        "Две модели дают одинаковое отражение на всех частотах, пока волна проходит слои без потерь.",
        21,
        gray,
    )
    line(53, 180, 1147, 180)
    text(53, 232, "Профили слоёв", 27, navy, True)
    text(53, 269, "Вес Z относительно левой среды, логарифмическая шкала", 17, gray)
    text(642, 232, "Разность долей отражённой мощности", 25, navy, True)
    text(642, 269, "s — доля мощности после одного прохода внутри слоя", 17, gray)
    line(110, 312, 140, 312, navy, 4)
    text(150, 318, "Оба", 18, navy, True)
    for x, label, color in [
        (245, "Профиль A", teal),
        (411, "Профиль B", rust),
        (723, "s = 0,50", teal),
        (912, "s = 0,90", rust),
    ]:
        line(x, 312, x + 30, 312, color, 4)
        text(x + 40, 318, label, 18, color, True)

    def Y(z):
        return round(479 - 43 * math.log2(float(z) * 4), 2)

    def X(i):
        return 110 + (i - 1) * 28

    svg.append('<rect x="306" y="348" width="56" height="252" fill="#e8edf2"/>')
    for z, label in [
        (2, "2"),
        (1, "1"),
        (0.5, "0,5"),
        (0.25, "0,25"),
        (0.125, "⅛"),
        (0.0625, "¹⁄₁₆"),
    ]:
        y = Y(z)
        line(110, y, 558, y)
        text(96, y + 6, label, 17, gray, False, "end")
    for i in range(1, 17):
        text(X(i) + 14, 628, i, 16, navy, i in (8, 9), "middle")
    for zs, lo, hi, color in (
        (a, 1, 8, navy),
        (a, 10, 17, navy),
        (a, 8, 10, teal),
        (b, 8, 10, rust),
    ):
        pts = [(X(i) + j, Y(zs[i])) for i in range(lo, hi) for j in (0, 28)]
        if lo == 8:
            pts = [(X(8), Y(zs[7]))] + pts + [(X(10), Y(zs[10]))]
        curve(pts, color, 4)
    text(334, 663, "Номер слоя", 18, gray, False, "middle")

    for i in range(-2, 3):
        value = i / 5
        y = 474 - i * 63
        line(700, y, 1140, y)
        text(
            689,
            y + 6,
            str(value).replace(".0", "").replace(".", ",").replace("-", "−"),
            17,
            gray,
            False,
            "end",
        )
        x = 920 + 110 * i
        line(x, 348, x, 600)
        text(
            x,
            628,
            str(i / 2).replace(".0", "").replace(".", ",").replace("-", "−"),
            17,
            gray,
            False,
            "middle",
        )
    text(920, 663, "x = cos(2ωτ)", 18, gray, False, "middle")
    for s, color in ((Q(9, 10), rust), (Q(1, 2), teal)):
        pts = []
        for j in range(-240, 241):
            x = Q(j, 240)
            delta = physical(a, x, s)[0] - physical(b, x, s)[0]
            pts.append((920 + float(x) * 220, 474 - 315 * float(delta)))
        curve(pts, color, 3.5)
        if s == Q(9, 10):
            y = round(pts[240][1], 2)
            svg.append(
                f'<circle cx="920" cy="{y}" r="7" stroke="#fff" stroke-width="2" fill="{rust}"/>'
            )
            text(940, 366, "+0,345", 18, rust, True)
    line(53, 690, 1147, 690)
    text(53, 729, "В слоях 8 и 9 вес отличается в 25 раз.", 21, navy, True)
    text(53, 762, "При s = 0,50 ошибка ±0,005 может это скрыть.", 19, gray)
    text(642, 729, "При s = 0,90 хватает одной пробы.", 21, navy, True)
    text(642, 762, "При x = 0 зазор с учётом ошибок больше ⅓.", 19, gray)
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    out = Path(sys.argv[1])
    write_file(out / "comparison.svg", chart(out))
