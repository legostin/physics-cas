"""Plot the three bands sufficient for the dictionary-free sign theorem."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file
from physics_cas.transport_moments import log_bounds


def chart(dest):
    r = json.loads((dest / "bao.json").read_text())
    data = r["input"]["data"]
    scale = Q(r["input"]["moments"]["radius"])
    (proof,) = r["moments"]["reversals"]
    a, b = map(Q, (proof["a"], proof["b"]))

    def span(channel, t):
        (obs,) = [row for row in data if row[1] == channel and Q(row[2]) == t]
        y, w = map(Q, obs[3:])
        return y - w * scale, y + w * scale

    def speed(t):
        return [(1 + t) * v for v in span("radial", t)]

    lower, upper = log_bounds(1 + a)
    lo, hi = span("distance", a)
    mean = (lo / upper, hi / lower)
    navy, teal, muted, rust, grid = "#102e45", "#006c62", "#456075", "#a34623", "#cbd9e0"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img" aria-labelledby="title desc">',
        '<title id="title">DESI DR2. Изменение взвешенной скорости P</title>',
        '<desc id="desc">При z равном 0,934 значение P выше его среднего с нуля и выше значения при 2,330. При плоской геометрии это требует двух разных знаков замедления.</desc>',
        '<rect width="1200" height="615" fill="#f7fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=17, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        svg.append(f'<path d="M{x:.2f} {y} L{u:.2f} {v}" stroke="{color}" stroke-width="{width}"/>')

    def x(z):
        return 345 + 78 * (float(z) - 28)

    def label(n):
        return f"{float(n):.3f}".replace(".", ",")

    text(40, 41, "PHYSICS CAS    /    035     +     DESI DR2", 15, teal, 700)
    text(39, 91, "Три измерения ограничивают историю расширения", 37, navy, 700)
    text(
        41,
        128,
        "P = (1 + z) D<tspan baseline-shift='sub' font-size='14'>H</tspan> / r<tspan baseline-shift='sub' font-size='14'>d</tspan>     ·     Среднее P от нуля до z взято по шкале ln(1 + z).",
        20,
        muted,
    )
    line(40, 153, 1160, 153)
    for tick in range(28, 36):
        line(x(tick), 202, x(tick), 432)
        text(x(tick), 188, tick, 16, muted, 400, "middle")
    text(42, 187, "Наблюдаемая величина", 16, muted)
    text(1152, 187, "Диапазон P", 16, muted, 400, "end")
    for i, (title, desc, bounds, color) in enumerate(
        [
            ("Среднее P", "от 0 до 0,934", mean, muted),
            ("P при z = 0,934", "LRG3 + ELG1", speed(a), teal),
            ("P при z = 2,330", "лес Лайман-α", speed(b), rust),
        ]
    ):
        y = 238 + 78 * i
        text(42, y, title, 21, color, 700)
        text(42, y + 23, desc, 16, muted)
        l, h = bounds
        line(x(l), y, x(h), y, color, 10)
        for edge in (l, h):
            line(x(edge), y - 13, x(edge), y + 13, color, 3)
        text(1152, y + 6, label(l) + " … " + label(h), 20, color, 700, "end")
    svg.append(
        f'<path d="M{x(mean[1]):.2f} 238 V356 M{x(speed(a)[0]):.2f} 202 V316" stroke="{muted}" stroke-dasharray="4 4" fill="none"/>'
    )
    line(40, 452, 1160, 452)
    text(
        41,
        492,
        "Ускорение при некотором 0 &lt; z &lt; 0,934. Замедление при некотором 0,934 &lt; z &lt; 2,330.",
        22,
        navy,
        700,
    )
    text(
        41,
        533,
        "Это два интервала существования. Положение перехода между режимами не определено.",
        18,
        muted,
    )
    text(
        41,
        583,
        "Плоская геометрия FLRW    /    Удвоенные табличные ошибки как жёсткие границы    /    DESI DR2, таблица IV",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    dest = parser.parse_args().output
    write_file(dest / "comparison.svg", chart(dest))
