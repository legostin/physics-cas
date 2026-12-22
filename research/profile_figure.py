"""Study 034. Matched forecast widths and a specific missed observation."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file

from .profile_survey import speed


def chart(dest):
    report = json.loads((dest / "eso.json").read_text())
    results = json.loads((dest / "summary.json").read_text())["held_out"]
    r = Q(report["input"]["tests"][0][1])
    dark, muted, teal, red, grid = "#112d45", "#415f76", "#007666", "#b03f26", "#cbd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img" aria-labelledby="title desc">',
        '<title id="title">Прогнозы на втором радиусе галактик SPARC</title>',
        '<desc id="desc">На общих 70 галактиках более строгий профиль даёт вдвое более узкий типичный прогноз. У ESO116-G012 он завышает скорость.</desc>',
        '<rect width="1200" height="615" fill="#f8fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=17, color=dark, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        svg.append(f'<path d="M{x:.2f} {y} L{u:.2f} {v}" stroke="{color}" stroke-width="{width}"/>')

    def decimal(v):
        return f"{float(v):.1f}".replace(".", ",")

    text(42, 44, "PHYSICS CAS     /     034     +     SPARC", 15, teal, 700)
    text(40, 94, "Как меняется прогноз при ослаблении условий на гало", 36, dark, 700)
    text(
        42,
        133,
        "Скорость на втором радиусе скрыта. Остальные точки ограничивают форму профиля и калибровку.",
        20,
        muted,
    )
    line(40, 160, 1160, 160)
    line(610, 185, 610, 488)
    text(42, 204, "Одни и те же 70 галактик", 23, dark, 700)
    text(42, 237, "Медианная ширина прогноза / скорость", 16, muted)
    text(570, 237, "Пересечения", 16, muted, 400, "end")
    text(644, 204, "ESO116-G012  ·  1,38 кпк", 23, dark, 700)
    text(644, 237, "Скорость вращения, км/с", 16, muted)

    def x(v):
        return 766 + 7.6 * (float(v) - 30)

    for tick in range(30, 81, 10):
        line(x(tick), 267, x(tick), 455)
        text(x(tick), 480, tick, 15, muted, 400, "middle")

    def span(y, name, values, color):
        a, b = (x(speed(v, r)) for v in values)
        text(644, y + 6, name, 17, color, 700)
        line(a, y, b, y, color, 6)
        for k in (a, b):
            line(k, y - 8, k, y + 8, color, 2)

    span(281, "Измерено", report["input"]["tests"][0][2], dark)
    for i, (key, label) in enumerate(
        [("2", "rρ убывает"), ("3", "ρ убывает"), ("rising", "ρ ≥ 0")]
    ):
        stats = results[key]["matched"]
        v = 100 * float(stats["median_relative_width"])
        color = red if stats["overlap"] != stats["available"] else teal
        y = 286 + 75 * i
        text(42, y + 6, label, 18, dark, 700)
        line(165, y, 165 + v * 4.6, y, color, 14)
        text(179 + v * 4.6, y + 6, decimal(v) + " %", 17, color, 700)
        text(570, y + 6, f"{stats['overlap']} / {stats['available']}", 18, dark, 700, "end")
        pred = report["models"][key]["predictions"][0]
        span(334 + 52 * i, label, pred["range"], color)
    line(40, 510, 1160, 510)
    text(
        42,
        550,
        "Для ESO116-G012 условие на rρ даёт минимум 57,03 км/с при верхней границе измерения 54,46 км/с.",
        19,
        dark,
        700,
    )
    text(
        42,
        585,
        "Убывание допускает постоянные участки. Интервалы заданы как жёсткие границы. Совпадение означает пересечение.",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    dest = parser.parse_args().output
    write_file(dest / "comparison.svg", chart(dest))
