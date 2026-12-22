"""Study 041. Two scalar projections and the joint curve at exact calibration."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(path):
    controls = json.loads((path / "controls.json").read_text())
    plan = json.loads((path / "plan.json").read_text())
    navy, teal, rust, gray, grid = "#132e44", "#00746a", "#a9401b", "#465f73", "#ced9df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Одна связь для двух частот</title>',
        '<desc id="desc">На каждой частоте можно воспроизвести сигнал. Два значения вместе лежат вне кривой при одной общей связи.</desc>',
        '<rect width="1200" height="790" fill="#f8fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def label(x, y, text, size=19, color=navy, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" fill="{color}">{text}</text>'
        )

    def line(x, y, u, v, color=grid, dash=""):
        svg.append(
            f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{2 if dash else 1}" {dash}/>'
        )

    def dot(x, y, color):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="7" stroke="{color}" stroke-width="4" fill="white"/>'
        )

    def X(a):
        return round(100 + (float(a) - 4) * 118, 2)

    def Y(b):
        return round(205 - (float(b) + 2) * 128, 2)

    def point(g):
        def val(key):
            q, z = map(Q, plan["input"]["points"][key][:2])
            return (q + g / 2 - z) / ((q - z) * (q + g / 2 - z) - g * z)

        return X(val("red")), Y(val("blue"))

    label(52, 45, "PHYSICS CAS     /     041     ·     СИНТЕТИЧЕСКИЙ ОПЫТ", 17, teal, True)
    label(50, 98, "Почему одного измерения недостаточно", 41, navy, True)
    label(
        52,
        138,
        "Каждая точка на кривой даёт два отклика при одном значении связи C и массе в квадрате C/2.",
        21,
        gray,
    )
    label(97, 186, "Отклик при z = 1,5", 18, gray)
    for tick in range(4, 10):
        line(X(tick), 205, X(tick), 653)
        label(X(tick), 680, str(tick), 18, gray, anchor="middle")
    for tick in (-2, -3, -4, -5):
        line(100, Y(tick), 738, Y(tick))
        label(78, Y(tick), str(tick).replace("-", "−"), 18, gray, anchor="end")
    label(735, 707, "Отклик при z = 0,7", 18, gray, anchor="end")
    lo, hi = map(Q, plan["input"]["models"]["axion"]["bounds"]["g"])
    points = [point(lo + (hi - lo) * i / 180) for i in range(181)]
    pathdata = " ".join(f"{x},{y}" for x, y in points)
    svg.append(f'<polyline points="{pathdata}" stroke="{teal}" stroke-width="4" fill="none"/>')
    x = X(Q(controls["forcing"]["red"]["gravity"]))
    y = Y(Q(controls["forcing"]["blue"]["gravity"]))
    aliases = {k: Q(v["g_squared"]) for k, v in controls["single_point_aliases"].items()}
    ax, ay = point(aliases["blue"])
    bx, by = point(aliases["red"])
    assert ay == y and bx == x
    dash = 'stroke-dasharray="6 5"'
    line(ax, y, x, y, rust, dash)
    line(x, by, x, y, rust, dash)
    dot(ax, y, teal)
    dot(x, by, teal)
    dot(x, y, rust)
    label(ax + 4, y - 20, "C = " + str(aliases["blue"]), 20, teal, True)
    label(x - 22, by + 12, "C = " + str(aliases["red"]), 20, teal, True, "end")
    label(x - 5, y - 22, "Пара G", 21, rust, True, "end")
    line(779, 192, 779, 675)
    label(814, 225, "Модель G", 24, rust, True)
    label(814, 264, "Гравитационная волна", 20)
    label(814, 292, "и электромагнитное поле", 20)
    label(814, 332, "(530/59, −30/11)", 26, rust, True)
    label(814, 415, "Модель A", 24, teal, True)
    label(814, 454, "Аксион и фотон", 20)
    label(814, 494, "По отдельности оба", 20)
    label(814, 522, "показания достижимы.", 20)
    label(814, 569, "Для совпадения нужны", 20)
    label(814, 597, "две разные связи.", 20, teal, True)
    line(52, 726, 1148, 726)
    label(
        52,
        760,
        "Показан срез при точной калибровке. Совместимость с погрешностями проверяется отдельно.",
        19,
        gray,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    out = Path(sys.argv[1])
    write_file(out / "comparison.svg", chart(out))
