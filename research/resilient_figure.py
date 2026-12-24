"""Curves from exact certificates. Floating point is used only for this illustration."""

import json
import sys
from math import expm1, log
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA, value


def draw(shape, desi):
    trial = next(t for t in desi["trials"] if t["ids"] == [1, 4])
    p, s = map(value, trial["nodes"][0]["fit"]["point"])
    edge = shape["boundary"]["upper"]
    a, b, k = map(value, (edge["a"], edge["b"], edge["growth"]))
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Две истории расширения и шесть радиальных измерений DESI DR2</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def text(x, y, s, size=18, col=INK, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" font-weight="{700 if bold else 400}" fill="{col}" text-anchor="{anchor}">{s}</text>'
        )

    def line(points, color=GRID, w=1):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(
            f'<polyline points="{coords}" stroke="{color}" stroke-width="{w}" stroke-linejoin="round" fill="none"/>'
        )

    def xy(z, h):
        return 86 + 310 * z, 538 - 83 * (h - 8)

    text(52, 57, "Что говорят шесть расстояний о нынешнем ускорении?", 34, INK, True)
    text(
        52,
        99,
        "DESI DR2    /    R = 10⁴ [ (1 + z) D_H / r_d ]⁻²    /    отрезки показывают выбранные допуски",
        21,
        MUTE,
    )
    for j in range(8, 13):
        x, y = xy(0, j)
        text(x - 16, y + 6, str(j), 18, MUTE, False, "end")
        line([(x, y), xy(2.4, j)])
    for j in range(5):
        x, y = xy(j / 2, 8)
        text(x, y + 32, f"{j / 2:g}".replace(".", ","), 18, MUTE, False, "middle")
        line([(x, y), xy(j / 2, 12.6)])
    text(456, 619, "Красное смещение z", 21, INK, False, "middle")
    line([xy(z / 100, p / (1 + z / 100) + s * (1 + z / 100) ** 2) for z in range(236)], SEA, 4)
    line(
        [
            xy(z / 100, a + b * (expm1(k * log(1 + z / 100)) - k * log(1 + z / 100)))
            for z in range(236)
        ],
        RED,
        4,
    )
    for name, g, x, l, u in shape["input"]["curve"]:
        xx, lo = xy(value(x) - 1, value(l))
        _, hi = xy(value(x) - 1, value(u))
        col = RED if g in edge["ignored"] else INK
        line([(xx, lo), (xx, hi)], col, 3)
        for yy in (lo, hi):
            line([(xx - 7, yy), (xx + 7, yy)], col, 3)
        if name == "joint":
            text(xx, lo + 28, "z = 0,934", 17, RED, True, "middle")
    for y, col, title, label, detail in (
        (196, SEA, "С ускорением", "Все шесть строк", "Степени 1 и 4"),
        (375, RED, "Без ускорения сегодня", "Пять из шести строк", "Граница K ≈ 3,2531"),
    ):
        line([(875, y), (933, y)], col, 4)
        text(875, y + 40, title, 22, col, True)
        text(875, y + 74, label, 19)
        text(875, y + 103, detail, 18, MUTE)
    return "\n".join(svg + ["</g></svg>\n"])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(
        folder / "expansion.svg",
        draw(*(json.loads((folder / (k + ".json")).read_text()) for k in ("shape", "desi"))),
    )
