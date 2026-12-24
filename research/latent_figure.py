"""Render exact forecast intervals and selected tolerance thresholds for study 060."""

import json
import sys
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA, value


def draw(data, checks):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Изотопный сдвиг иттербия и чувствительность к допускам</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def label(x, y, text, n=17, c=INK, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{n}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" fill="{c}">{text}</text>'
        )

    def line(x, y, u, v, c=GRID, w=1):
        svg.append(
            f'<line x1="{x:.2f}" y1="{y:.2f}" x2="{u:.2f}" y2="{v:.2f}" stroke="{c}" stroke-width="{w}"/>'
        )

    label(45, 43, "PHYSICS CAS    /    060    •    ИТТЕРБИЙ", 16, SEA, True)
    label(43, 89, "Какая поправка согласует модель с измерениями?", 31, INK, True)
    label(
        45,
        125,
        "Сдвиг линии 431 нм для пары 168 и 174. В каждом расчёте заново подбираются скрытые вклады.",
        19,
        MUTE,
    )
    line(45, 149, 1155, 149)
    label(45, 194, "Прогноз до открытия показания", 23, INK, True)
    label(652, 194, "Минимальная поправка к X", 23, INK, True)
    label(45, 225, "Отклонение от измеренного центра, кГц", 17, MUTE)
    label(652, 225, "Относительный допуск для каждого коэффициента, %", 17, MUTE)

    def x0(x):
        return 140 + 45 * (x + 2)

    for x in range(-2, 9, 2):
        line(x0(x), 265, x0(x), 515, INK if x == 0 else GRID, 2 if x == 0 else 1)
        label(x0(x), 544, str(x), 16, MUTE, False, "middle")
    actual = data["opened"]["input"]["rows"]["nm431"][1][0]
    for i, (name, title) in enumerate((("light", "X"), ("field", "F"), ("quadratic", "G⁽²⁾"))):
        t = next(t for t in data["forecast"]["trials"] if t["effects"] == [name])
        a, b = [(value(v) - value(actual[0])) / 1000 for v in t["ranges"][0]]
        y = 300 + 89 * i
        label(60, y + 6, title, 20, INK, True)
        line(x0(a), y, x0(b), y, RED, 8)
        for x in (a, b):
            line(x0(x), y - 11, x0(x), y + 11, RED, 2)
        pos = x0(0) + 15 if i == 0 else x0(a) - 16
        label(
            pos,
            y + 6,
            f"{a:.2f} … {b:.2f}".replace(".", ","),
            16,
            RED,
            True,
            "start" if i == 0 else "end",
        )
    label(45, 590, "Вертикаль у нуля показывает измерение.", 17, MUTE)
    label(45, 617, "Его допуск ±6,7 Гц меньше толщины линии.", 17, MUTE)
    for i in range(5):
        y = 514 - 60 * i
        line(700, y, 1145, y)
        label(682, y + 6, str(i), 16, MUTE, False, "end")
    for k in (0, 1, 3, 5, 10, 15, 17):
        x = 700 + 26 * k
        line(x, 264, x, 514)
        label(x, 544, str(k), 16, MUTE, False, "middle")
    for r in checks["sensitivity"]:
        k = r["scale"]
        x, y = 700 + 26 * k, 514 - 6000 * value(r["radius"])
        col = RED if k == 1 else SEA
        line(x, 514, x, y, col, 3)
        svg.append(f'<circle cx="{x}" cy="{y:.2f}" r="6" fill="{col}"/>')
        if k == 1:
            label(x + 12, y - 6, "3,65 %", 17, RED, True)
    label(652, 590, "По горизонтали — множитель погрешностей", 17, MUTE)
    label(652, 617, "всех входных измерений, включая массы.", 17, MUTE)
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    path = Path(sys.argv[1])
    reports = json.loads((path / "latent.json").read_text())["results"]
    controls = json.loads((path / "controls.json").read_text())
    write_file(path / "ytterbium.svg", draw(reports, controls))
