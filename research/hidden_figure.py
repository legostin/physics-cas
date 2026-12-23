"""Plot the actual forward characteristic root along the crossed-field ray."""

import json
import sys
from pathlib import Path

import sympy as sp

from physics_cas import hidden
from physics_cas.causality_symbol import System, check, v
from physics_cas.hidden_cone import hessian, scale
from physics_cas.hidden_probes import components
from physics_cas.hidden_space import labels
from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def curve(run):
    spec = run["input"]
    _, space, _, sample = hidden.run(spec)
    point = components(space, spec["rays"]["cross"]["point"])
    H = hessian(space, sample, tuple(scale * x for x in point))
    points = []
    for i in range(33):
        s = sp.Rational(i, 128)
        sys = System(3, labels(3), H.xreplace({scale: s}))
        P, _ = sys.physical([0, 0, 1])
        roots = sp.Poly(P.det(method="domain-ge"), v).intervals(
            eps=sp.Rational(1, 10**12), fast=True
        )
        check(sum(mult for _, mult in roots) == 12 and sys.positive)
        lo, hi = roots[-1][0]
        points.append((float(s), float(10**6 * ((lo + hi) / 2 - 1))))
    return points


def draw(runs):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Скорость самой быстрой моды на скрещённых полях</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def text(x, y, s, size=18, col=INK, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" fill="{col}" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}">{s}</text>'
        )

    def path(points, color=GRID, w=1):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(
            f'<polyline points="{coords}" stroke="{color}" stroke-width="{w}" fill="none" stroke-linejoin="round"/>'
        )

    text(52, 57, "Скрытое взаимодействие трёх полей", 35, INK, True)
    text(
        52,
        98,
        "Отклонение максимальной скорости вдоль оси 3 от скорости света, миллионные доли",
        22,
        MUTE,
    )

    def xy(x, y):
        return 104 + 3400 * x, 351 - 24 * y

    for k in range(-8, 9, 4):
        x, y = xy(0, k)
        path([(x, y), xy(0.25, k)], INK if k == 0 else GRID, 1.5 if k == 0 else 1)
        text(x - 17, y + 6, f"{k:+d}" if k else "0", 18, MUTE, False, "end")
    for i in range(6):
        x, y = xy(0.05 * i, -8)
        path([(x, y), xy(0.05 * i, 8)])
        text(x, y + 31, f"{0.05 * i:.2f}".replace(".", ","), 18, MUTE, False, "middle")
    text(532, 623, "Амплитуда фона  s", 20, INK, False, "middle")
    for key, color, name in (("volume", RED, "Исходная"), ("repair", SEA, "С поправкой")):
        data = curve(runs[key])
        coords = [xy(*p) for p in data]
        path(coords, color, 4)
        x, y = coords[-1]
        svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" fill="{color}"/>')
        text(x + 23, y - 6, name, 19, color, True)
        text(x + 23, y + 24, f"{data[-1][1]:+.3f}".replace(".", ","), 24, color, True)
    text(975, 358, "Свет", 18, MUTE)
    text(137, 208, "На радиальных фонах обе", 19, INK)
    text(137, 237, "модели совпадают с Максвеллом.", 19, INK)
    svg.append("</g></svg>\n")
    return "\n".join(svg)


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    runs = json.loads((folder / "hidden.json").read_text())["results"]
    write_file(folder / "speed.svg", draw(runs))
