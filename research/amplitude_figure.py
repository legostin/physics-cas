"""Illustrate the synthesized counterexample and error budgets. Plotting only."""

import json
import sys
from math import log10
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA, value


def draw(data, controls):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Перенос между массами и цена различимости двух моделей</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def label(x, y, s, size=18, col=INK, weight=400, align="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{col}" font-weight="{weight}" text-anchor="{align}">{s}</text>'
        )

    def line(points, color=GRID, w=1):
        pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="{w}"/>')

    def dot(x, y, col):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" fill="{col}" stroke="white" stroke-width="2"/>'
        )

    label(44, 48, "Как отличить два закона рассеяния", 34, INK, 700)
    label(
        45,
        84,
        "Законы совпадают при m² = 1 для всех энергий и углов. При m² = 10 возникает измеримая разность.",
        20,
        MUTE,
    )
    line([(45, 111), (1155, 111)])
    label(45, 153, "Разность амплитуд", 24, INK, 700)
    label(651, 153, "Диаметр оценки коэффициента", 24, INK, 700)
    label(45, 184, "Идеальный сигнал в одной поляризации", 17, MUTE)
    label(651, 184, "Одна надёжная пара, ошибка каждого ответа ≤ 0,01", 17, MUTE)

    def pos(x, y):
        return 91 + 465 * x, 243 - 14 * y

    def scale(v):
        return 704 + 425 * (log10(v) + 3) / 3

    for n in range(0, 19, 6):
        left = pos(0, -n)
        line([left, pos(1, -n)])
        label(left[0] - 13, left[1] + 6, str(-n), 16, MUTE, 400, "end")
    for n in range(5):
        x = n / 4
        a, y = pos(x, 0)
        line([pos(x, 0), pos(x, -18)])
        label(a, 524, f"{x:g}".replace(".", ","), 16, MUTE, 400, "middle")
    label(324, 553, "Передача импульса  −t", 17, MUTE, 400, "middle")
    line([pos(0, 0), pos(1, 0)], SEA, 3)
    m1, m2 = map(value, data["input"]["masses2"])
    line([pos(i / 160, 2 * (m1 - m2) * (i / 160) ** 2) for i in range(161)], RED, 3)
    label(478, 232, "m² = 1", 17, SEA, 700)
    label(462, 375, "m² = 10", 17, RED, 700)
    limits = controls["design"]["diameters"]
    for j, k in enumerate("DABC"):
        v = limits["lab" + k]
        r = data["probes"][k.lower() + "1"]
        x = -value(r["t"])
        y = value(r["row"][3]) + m1 * value(r["row"][1]) / 2
        dot(*pos(x, y), RED)
        a, b = pos(x, y)
        label(a - 13, b + 23, k, 16, INK, 700, "middle")
        off = 252 + 65 * j
        label(672, off + 6, k, 19, INK, 700, "middle")
        end = scale(value(v))
        col = RED if value(v) > 0.05 else SEA
        line([(704, off), (end, off)], col, 7)
        dot(end, off, col)
        label(
            end + (21 if k == "A" else 11),
            off + 6,
            f"{value(v):.4f}".replace(".", ","),
            16,
            col,
            700,
        )
    limit = scale(0.05)
    line([(limit, 234), (limit, 487)], INK, 1.8)
    label(limit, 222, "Порог 0,05", 16, INK, 700, "middle")
    line([(704, 495), (1129, 495)])
    for j in range(4):
        v = 10 ** (j - 3)
        x = scale(v)
        line([(x, 495), (x, 501)], MUTE)
        label(x, 524, str(v).replace(".", ","), 16, MUTE, 400, "middle")
    label(917, 553, "Логарифмическая шкала", 17, MUTE, 400, "middle")
    line([(45, 577), (1155, 577)])
    label(
        45,
        611,
        "План выбирает A, B и C. Каждая лаборатория даёт два показания при одинаковом t.",
        19,
        INK,
        700,
    )
    label(
        45,
        641,
        "При одном отказе у любых двух объяснений остаётся хотя бы одна общая надёжная пара. Данные синтетические.",
        17,
        MUTE,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(
        folder / "transfer.svg",
        draw(*[json.loads((folder / (k + ".json")).read_text()) for k in ("planes", "controls")]),
    )
