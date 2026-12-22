"""Posterior ranges after individual and combined light observations."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(dest):
    def load(name):
        return json.loads((dest / f"{name}.json").read_text())

    def span(name):
        return load(name)["effects"]["composition"]["prior"]["range"]

    checks = load("controls")
    singles = checks["singles"]
    navy, muted, teal, grid = "#152d43", "#425c71", "#006858", "#d2dee6"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img" aria-labelledby="title desc">',
        '<title id="title">Различимость составов по совместным наблюдениям света</title>',
        '<desc id="desc">По отдельности все шесть измерений допускают ноль. При паре low и wide эффект положителен. С неизвестным смещением нужна калибровка.</desc>',
        '<rect width="1200" height="615" fill="#f7f9fb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=17, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        svg.append(f'<path d="M{x:.2f} {y} L{u:.2f} {v}" stroke="{color}" stroke-width="{width}"/>')

    def percent(v):
        return f"{v:.2f}".replace(".", ",").replace("-", "−")

    def interval(x, y, raw):
        a, b = (float(100 * Q(v)) for v in raw)
        color = teal if a > 0 else muted
        line(x(a), y, x(b), y, color, 6)
        for v in (a, b):
            line(x(v), y - 9, x(v), y + 9, color, 3)
        return f"{percent(a)} … {percent(b)} %"

    def left(v):
        return 177 + 13 * v

    def right(v):
        return 695 + 85 * v

    text(40, 37, "PHYSICS CAS     /     033     •     МОДЕЛЬНЫЕ ДАННЫЕ", 15, teal, 700)
    text(40, 82, "Можно ли объяснить обе орбиты одной геометрией?", 33, navy, 700)
    line(40, 106, 1160, 106)
    line(600, 131, 600, 512)
    text(40, 151, "Добавляем один луч", 23, navy, 700)
    text(40, 180, "Все шесть интервалов содержат ноль", 18, muted)
    for val in range(0, 31, 5):
        line(left(val), 205, left(val), 463, grid if val else navy, 1 if val else 2)
        text(left(val), 489, f"{val} %", 15, muted, anchor="middle")
    for i, label in enumerate(("low", "mid", "high", "wide", "noisy", "precise")):
        y = 222 + 44 * i
        text(41, y + 5, label, 17)
        interval(left, y, singles[label])

    text(637, 151, "Добавляем два луча", 23, navy, 700)
    text(637, 180, "Пара low и wide при разной калибровке", 18, muted)
    for val in range(6):
        line(right(val), 206, right(val), 465, grid if val else navy, 1 if val else 2)
        text(right(val), 489, f"{val} %", 15, muted, anchor="middle")
    limits = [
        load("shell")["effects"]["composition"]["design"]["hidden"],
        checks["uncalibrated_limit"],
        load("drift")["effects"]["composition"]["design"]["hidden"],
    ]
    for i, (title, raw) in enumerate(
        [
            ("Без сдвига", span("pair")),
            ("С неизвестным сдвигом", checks["uncalibrated"]),
            ("После калибровки", span("calibrated")),
        ]
    ):
        y = 252 + i * 89
        txt = interval(right, y, raw)
        h = right(float(100 * Q(limits[i])))
        svg.append(f'<path d="M{h - 6:.2f} {y + 21} l6 -11 6 11 Z" fill="#b05218"/>')
        svg.append(f'<rect x="633" y="{y - 49}" width="525" height="33" fill="#f7f9fb"/>')
        text(637, y - 26, title, 17, navy, 700)
        text(1155, y - 26, txt, 17, teal if Q(raw[0]) > 0 else muted, 700, "end")
    line(40, 522, 1160, 522)
    text(
        40,
        554,
        "Полосы показывают допустимые значения Δ = (Cᴮ − Cᴬ) / Cᴬ после измерений. Шкалы различаются.",
        18,
        navy,
        700,
    )
    text(
        40,
        586,
        "Треугольники справа показывают максимальный скрытый модуль до измерений. В модели задано Δ = 1,25 %.",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    dest = parser.parse_args().output
    write_file(dest / "comparison.svg", chart(dest))
