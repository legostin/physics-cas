"""Paired potential profiles and directly computed transmission probabilities."""

import json
import sys
from fractions import Fraction
from pathlib import Path

from physics_cas.lab import write_file

INK, SUB, BLUE, RED, GRID = "#152d3e", "#465f70", "#006e78", "#cb481b", "#d4dee0"


def profile(mode, bounds, u):
    lo, hi = map(float, bounds)
    x = lo + (hi - lo) * u
    q, l, v = [float(Fraction(mode[k])) for k in ("charge_squared", "lambda", "eigenvalue")]
    return (x * x - 2 * x**3 + q * x**4 - l) * (mode["level"] - v * x + 4 * q * x * x)


def draw(report):
    data = report["probe"]
    case = report["pairs"]["2_3"][1]
    scale = float(Fraction(case["frequency_ratio"]))
    one, two = data["horizons"]
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="634" viewBox="0 0 1180 634">',
        "<title>Обмен горизонтами и прохождение волны для пары G₂ и E₃</title>",
        '<rect width="1180" height="634" fill="#fbfcfa"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def label(x, y, s, size=18, color=INK, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, color=GRID, w=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{w}"/>')

    def dot(x, y):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5" stroke="{RED}" stroke-width="2.7" fill="#fbfcfa"/>'
        )

    def pct(z):
        return f"{100 * float(z):.2f} %".replace(".", ",")

    label(
        46,
        46,
        "PHYSICS CAS    /    048                                    ГРАВИТАЦИЯ И ЭЛЕКТРОМАГНЕТИЗМ",
        15,
        BLUE,
        700,
    )
    label(44, 96, "Две волновые задачи с одним барьером", 37, INK, 700)
    label(
        46,
        132,
        "Пара G₂ и E₃ на разных заряженных фонах. Второй интервал развёрнут, частоты связаны как Ω₁ = 11 Ω₂ / 175.",
        19,
        SUB,
    )
    line(46, 159, 1134, 159)
    label(46, 200, "Потенциал между горизонтами", 23, INK, 700)
    line(49, 235, 82, 235, BLUE, 4)
    label(94, 241, "G₂   ·   10³ U₁", 17)
    dot(263, 235)
    label(281, 241, "E₃   ·   10³ (11/175)² U₂", 17)
    for j in range(4):
        y = 502 - 74 * j
        line(93, y, 626, y)
        label(78, y + 6, f"{0.4 * j:.1f}".replace(".", ","), 16, SUB, 400, "end")
    pts = []
    for i in range(201):
        u = i / 200
        pts.append(f"{93 + 533 * u:.2f},{502 - 185000 * profile(case['source'], one, u):.2f}")
    svg.append(f'<polyline points="{" ".join(pts)}" stroke="{BLUE}" stroke-width="4" fill="none"/>')
    for i in range(17):
        u = i / 16
        dot(93 + 533 * u, 502 - 185000 * scale**2 * profile(case["target"], two, 1 - u))
    for j, col in enumerate((BLUE, RED)):
        y = 545 + 32 * j
        label(46, y, ("G₂", "E₃")[j], 18, col, 700)
        label(93, y, ("Космологический", "Событийный")[j], 17, col)
        label(626, y, ("Событийный", "Космологический")[j], 17, col, 400, "end")
        label(349, y, ("x₁  →", "←  x₂")[j], 18, col, 700, "middle")
    line(678, 185, 678, 586)
    label(723, 200, "Доля прошедшей волны", 23, INK, 700)
    label(723, 236, "Два независимых расчёта  |T|²", 17, SUB)
    for i, row in enumerate(data["scattering"]):
        y = 284 + i * 88
        label(723, y, "Ω₁ = " + row["source"].replace(".", ","), 18, INK, 700)
        label(1134, y, pct(row["source_probability"]), 19, INK, 700, "end")
        for j, k in enumerate(("source", "target")):
            yy = y + 19 + j * 10
            line(723, yy, 1134, yy, GRID, 6)
            line(723, yy, 723 + float(row[k + "_probability"]) * 411, yy, (BLUE, RED)[j], 6)
    label(723, 546, "Без пересчёта частоты при Ω₂ = 0,035", 17, SUB)
    label(723, 576, "у E₃ получается |T|² ≈ 7,87 × 10⁻¹².", 18, INK, 700)
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(
        folder / "comparison.svg", draw(json.loads((folder / "scattering.json").read_text()))
    )
