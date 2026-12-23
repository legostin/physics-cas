"""Exterior window from the stationary values of the RN–de Sitter lapse."""

import json
import sys
from fractions import Fraction
from math import sqrt
from pathlib import Path

from physics_cas.lab import write_file

INK, GRAY, SEA, RED, PAPER, GRID = "#142f44", "#47626f", "#00635e", "#a1402c", "#fafbf7", "#d9e1de"


def window(q):
    a = sqrt(9 - 8 * q)
    u = 2 / (3 + a)
    v = 2 / (3 - a)
    return max(0, v * v * (1 - v) / 2), u * u * (1 - u) / 2


def draw(samples):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Тороидальные расширения внешней области заряженной чёрной дыры</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def label(x, y, s, size=17, col=INK, bold=False, align="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{col}" font-weight="{700 if bold else 400}" text-anchor="{align}">{s}</text>'
        )

    def line(x, y, u, v, col=GRID, width=1):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke-width="{width}" stroke="{col}"/>'
        )

    def panel(left, start, end, low, high, xs, ys, ids):
        def X(q):
            return left + 466 * (q - start) / (end - start)

        def Y(k):
            return 510 - 304 * (k - low) / (high - low)

        def xy(q, k):
            return f"{X(q):.2f},{Y(k):.2f}"

        for q in xs:
            line(X(q), 206, X(q), 510)
            label(X(q), 535, f"{q:g}", 15, GRAY, align="middle")
        for k in ys:
            line(left, Y(k), left + 466, Y(k))
            label(left - 11, Y(k) + 5, f"{k:g}", 15, GRAY, align="end")
        grid = [start + (9 / 8 - start) * i / 300 for i in range(301)]
        for ok, color in ((False, "#f2c8b7"), (True, "#5cb7aa")):
            top = []
            bottom = []
            for q in grid:
                a, b = window(q)
                split = max(a, min(b, q / 16)) if q > 1 else b
                lower, upper = (split, b) if ok else (a, split)
                if upper > low and upper > lower:
                    top.append(xy(q, upper))
                    bottom.append(xy(q, max(lower, low)))
            points = " ".join(top + bottom[::-1])
            svg.append(
                f'<polygon points="{points}" fill="{color}" stroke="{color}" stroke-width="1"/>'
            )
        line(left, 510, left + 466, 510, GRAY)
        line(left, 510, left, 206, GRAY)
        label(left - 12, 188, "λ", 20, INK, True, "end")
        label(left + 488, 535, "q", 20, INK, True)
        for key, dx, dy, text in ids:
            row = samples[key]
            x, y = X(float(Fraction(row["q"]))), Y(float(Fraction(row["lambda"])))
            color = SEA if row["status"] == "circle_witness" else RED
            line(x, y, x + dx, y + dy, color, 1.5)
            svg.append(
                f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" stroke="white" stroke-width="2" fill="{color}"/>'
            )
            label(
                x + dx + (6 if dx > 0 else -6),
                y + dy + 5,
                text,
                16,
                color,
                True,
                "start" if dx > 0 else "end",
            )

    label(42, 41, "PHYSICS CAS     /     050     •     ГЕОМЕТРИЯ", 16, SEA, True)
    label(42, 86, "Когда можно добавить компактное измерение?", 36, INK, True)
    label(
        42,
        121,
        "Условие Риччи на светоподобных векторах во всей статической области между горизонтами",
        20,
        GRAY,
    )
    label(92, 172, "Семейство с тремя горизонтами", 21, INK, True)
    label(690, 172, "Увеличенный участок при q ≥ 1", 21, INK, True)
    panel(
        92,
        0.45,
        1.15,
        0,
        0.08,
        [0.5, 0.6, 0.7, 0.8, 0.9, 1, 1.1],
        [0, 0.02, 0.04, 0.06, 0.08],
        [("right", 17, 30, "B"), ("l1", -28, 25, "Равные температуры"), ("left", -34, -10, "A")],
    )
    panel(
        690,
        1,
        1.13,
        0.06,
        0.076,
        [1, 1.025, 1.05, 1.075, 1.1, 1.125],
        [0.06, 0.064, 0.068, 0.072, 0.076],
        [("left", -32, -32, "A"), ("given", -26, 76, "Граница  λ = q/16")],
    )
    line(43, 575, 75, 575, SEA, 9)
    label(86, 582, "Построена окружность", 19, SEA, True)
    line(385, 575, 417, 575, RED, 9)
    label(430, 582, "Исключён тор любой размерности", 19, RED, True)
    label(1160, 582, "q = Q²    •    λ = Λ₄/3    •    M = 1", 18, GRAY, False, "end")
    label(
        42,
        626,
        "A и B связаны преобразованием волновой задачи из работы 048. Ограничение на геометрию у них разное.",
        18,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    points = {}
    for name in ("contrast", "thermal", "boundary"):
        points.update(json.loads((root / (name + ".json")).read_text())["patches"])
    write_file(root / "window.svg", draw(points))
