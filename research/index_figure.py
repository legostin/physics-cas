"""The same two-power response at all 23 retained source rows."""

import json
import sys
from fractions import Fraction as Q
from math import sqrt
from pathlib import Path

from physics_cas.contrast import dot
from physics_cas.lab import write_file

from .index_inputs import catalog


def chart(folder):
    data = json.loads((folder / "upper.json").read_text())
    spec = data["input"]
    point = next(iter(data["models"].values()))["training_formula"]
    weights = [Q(point["weights"][k]) for k in spec["features"]]
    a, b = map(Q, point["coefficients"])
    radii = {k: r for _, _, items in catalog().values() for r, k, *_ in items}
    ink, muted, red, grid = "#142b44", "#445f73", "#af4224", "#cedce3"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="750" viewBox="0 0 1200 750" role="img" aria-labelledby="title desc">',
        '<title id="title">Одна кривая отклика для D631-7 и DDO168</title>',
        '<desc id="desc">Кружки модели лежат внутри всех 23 интервалов. Границу разности коэффициентов задают три выделенных радиуса.</desc>',
        '<rect width="1200" height="750" fill="#f7fafc"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def text(x, y, label, size=19, color=ink, bold=False, anchor="start"):
        out.append(
            f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" font-size="{size}" font-weight="{700 if bold else 400}" fill="{color}">{label}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        out.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{color}" stroke-width="{width}"/>'
        )

    def ypos(y):
        return 531 - (float(y) - 300) * 0.295

    text(48, 46, "SPARC    /    047      •      Верхняя граница", 18, muted, True)
    text(48, 93, "Одна функция отклика, два коэффициента при радиусе", 35, ink, True)
    text(
        48,
        132,
        "Наблюдаемое ускорение с общей для каждой галактики поправкой  ·  (км/с)²/кпк",
        22,
        muted,
    )
    for j, (g, name, tone, end) in enumerate(
        [("A", "D631-7", "#1563a0", 8), ("B", "DDO168", "#007764", 5)]
    ):
        start = 100 + 554 * j
        gain = Q(spec["calibration"][g])
        k = weights[3] + weights[6 + j]
        text(start, 188, name + "     K ≈ " + f"{float(k):.3f}".replace(".", ","), 24, tone, True)

        def xpos(r, start=start, end=end):
            return start + 466 * float(r) / end

        for y in range(400, 1300, 200):
            line(start, ypos(y), start + 466, ypos(y))
            text(start - 11, ypos(y) + 6, str(y), 16, muted, False, "end")
        line(start, 531, start + 466, 531, muted)
        for t in range(0, end + 1, 2 if j == 0 else 1):
            text(xpos(t), 556, str(t), 17, muted, False, "middle")
        for key, group, *terms, (l, h) in spec["train"]:
            if group != g:
                continue
            critical = key in {"r35", "r94", "r98"}
            color = red if critical else tone
            x = xpos(radii[key])
            lo, hi = ypos(Q(l) * gain), ypos(Q(h) * gain)
            z = dot(weights, tuple(map(Q, terms)))
            y = ypos(sqrt(min(a * z, b * z * z)))
            line(x, hi, x, lo, color, 2)
            for v in (lo, hi):
                line(x - 6, v, x + 6, v, color, 2)
            out.append(
                f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" stroke="white" stroke-width="1.5" fill="{color}"/>'
            )
            if critical:
                text(x, hi - 13, key, 17, red, True, "middle")
    text(600, 591, "Радиус в каталоге, кпк", 18, muted, False, "middle")
    line(48, 615, 1152, 615)
    text(
        48,
        654,
        "Вертикали показывают интервалы при ρ = 1,25. Кружки показывают расчёт по одной формуле.",
        21,
    )
    text(
        48,
        696,
        "Три выделенных радиуса исключают равные K даже при свободном выборе отклика в классе.",
        21,
        red,
        True,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(folder / "comparison.svg", chart(folder))
