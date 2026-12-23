"""The three SPARC bins whose coefficient constraints contradict one another."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(folder):
    data = json.loads((folder / "controls.json").read_text())["conflict"]
    lower, upper = (float(Q(data[k])) for k in ("lower", "upper"))
    blue, green, red, ink, muted, grid = (
        "#245798",
        "#007260",
        "#b24624",
        "#122f43",
        "#466275",
        "#cfdae0",
    )
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Совместное ограничение по трём строкам SPARC</title>',
        '<desc id="desc">Строки b02 и b07 требуют B не меньше 1,1157. Строки b07 и b13 требуют B не больше 1,0889.</desc>',
        '<rect width="1200" height="790" fill="#f8fafb"/>',
        '<defs><clipPath id="frame"><rect x="115" y="158" width="706" height="315"/></clipPath></defs>',
        '<g font-family="Arial, sans-serif">',
    ]

    def text(x, y, s, size=20, color=ink, bold=False, anchor="start"):
        weight = "bold" if bold else "normal"
        out.append(
            f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" fill="{color}" font-weight="{weight}" font-size="{size}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        out.append(
            f'<path d="M{x:.2f},{y:.2f} L{u:.2f},{v:.2f}" stroke="{color}" stroke-width="{width}"/>'
        )

    def num(v, places=2):
        return f"{v:.{places}f}".replace(".", ",")

    def X(v):
        return 115 + 706 * (v - 1.06) / 0.08

    def Y(v):
        return 473 - 315 * (v - 1.40) / 0.045

    text(54, 54, "Три наблюдения исключают общую формулу", 34, ink, True)
    text(54, 93, "SPARC   /   Проверяем  y² = Ax + Bx²   при множителе допуска 1,08", 22, muted)
    text(54, 138, "Границы для A", 20, ink, True)
    for i in range(5):
        v = 1.4 + 0.01 * i
        line(115, Y(v), 821, Y(v))
        text(98, Y(v) + 6, num(v), 17, muted, anchor="end")
    for i in range(5):
        v = 1.06 + 0.02 * i
        line(X(v), 158, X(v), 473)
        text(X(v), 501, num(v), 17, muted, anchor="middle")
    text(849, 500, "B", 20, ink, True)
    lines = [tuple(float(Q(x)) for x in v) for v in data["lines"]]
    out.append('<g clip-path="url(#frame)">')
    for (u, x), color in zip(lines, (blue, green, red), strict=True):
        line(115, Y(u - x * 1.06), 821, Y(u - x * 1.14), color, 4)
    out.append("</g>")
    a, x = lines[1]
    for v in (lower, upper):
        out.append(
            f'<path d="M{X(v):.2f},{Y(a - x * v):.2f} V473" stroke="{muted}" stroke-dasharray="6 6" fill="none"/>'
        )
        out.append(
            f'<circle cx="{X(v):.2f}" cy="{Y(a - x * v):.2f}" r="6" fill="{ink}" stroke="#fff" stroke-width="2"/>'
        )
    for j, (label, desc, color) in enumerate(
        (
            ("b02", "A не выше синей", blue),
            ("b07", "A не ниже зелёной", green),
            ("b13", "A не выше красной", red),
        )
    ):
        y = 194 + 102 * j
        line(880, y - 6, 917, y - 6, color, 4)
        text(932, y, label, 22, color, True)
        text(880, y + 33, desc, 20)
    line(54, 532, 1146, 532)
    text(54, 574, "Два несовместимых требования к B", 24, ink, True)
    line(115, 661, 821, 661, grid, 3)
    for i in range(5):
        v = 1.06 + 0.02 * i
        line(X(v), 650, X(v), 673, muted)
        text(X(v), 700, num(v), 17, muted, anchor="middle")
    for v, start, color, tag, anchor in (
        (upper, 1.06, red, "b07 + b13", "end"),
        (lower, 1.14, blue, "b02 + b07", "start"),
    ):
        line(X(start), 661, X(v), 661, color, 8)
        line(X(v), 647, X(v), 675, color, 3)
        text(X(v), 632, tag + "   ≈ " + num(v, 5), 18, color, True, anchor)
    text(879, 648, "Интервалы", 21, ink, True)
    text(879, 677, "не пересекаются", 21, ink, True)
    text(
        54,
        755,
        "x — барионное ускорение,  y — наблюдаемое.  Единица ускорения 10⁻¹⁰ м/с².",
        18,
        muted,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(folder / "comparison.svg", chart(folder))
