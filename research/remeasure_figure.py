"""Compare two-model risks before remeasurement and the bands after opening it."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(folder):
    def result(k):
        return json.loads((folder / (k + ".json")).read_text())["intervals"]

    def decimal(x, n):
        return f"{float(x):.{n}f}".replace(".", ",")

    def interval(lo, hi):
        n = 10**6
        return decimal(Q((lo * n) // 1, n), 6) + " … " + decimal(Q(-((-hi * n) // 1), n), 6)

    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1160 860">',
        "<title>Выбор одного повторного измерения до открытия ответа</title>",
        f'<rect width="1160" height="860" fill="{PAPER}"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def label(x, y, t, size=18, color=INK, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}" font-weight="{700 if bold else 400}">{t}</text>'
        )

    def line(x, y, a, b, color=GRID, w=1):
        svg.append(
            f'<path d="M{x:.2f} {y}L{a:.2f} {b}" fill="none" stroke="{color}" stroke-width="{w}"/>'
        )

    labels = {
        "Ti_TA6V": "Солнце · Ti − TA6V",
        "sunTi": "Солнце · Be − Ti",
        "be_al": "Солнце · Be − Al",
        "be_ti": "Земля · Be − Ti",
        "Al_PtRh": "Солнце · Al − PtRh",
        "ti_pt": "Земля · TA6V − PtRh",
        "labTi": "Лаборатория · Be − Ti",
    }
    plan = result("plan")["repeat"]
    choices = plan["candidates"]
    first = plan["best"]
    label(40, 52, "Какое измерение стоит повторить?", 34, INK, True)
    label(
        40,
        90,
        "До открытия ответа. Одна из семи погрешностей уменьшается в 1000 раз. Меньший радиус лучше.",
        19,
        MUTE,
    )
    label(40, 146, "Источник и пара", 18, MUTE, True)
    label(318, 146, "Радиус ошибки прогноза часов в худшем случае", 18, MUTE, True)
    label(1120, 146, "Границы радиуса", 18, MUTE, True, "end")
    for i, k in enumerate(sorted(choices, key=lambda name: Q(choices[name]["upper"]))):
        lo, hi = [Q(choices[k][s]) for s in ("lower", "upper")]
        y = 187 + i * 42
        left, right = 318 + 7600 * float(lo), 318 + 7600 * float(hi)
        color = SEA if k == first else INK
        label(40, y + 6, labels[k], 19, color, k == first)
        line(318, y, 850, y, GRID, 6)
        line(318, y, left, y, color, 7)
        if right - left >= 0.01:
            line(left, y, right, y, RED, 7)
        line(right, y - 6, right, y + 6, color, 2)
        label(1120, y + 6, interval(lo, hi), 18, color, k == first, "end")
    line(40, 479, 1120, 479)
    label(40, 526, "После открытия ответов", 26, INK, True)
    label(1120, 525, "Допустимый отклик E", 18, MUTE, True, "end")

    def px(v):
        return 318 + 3300 * (float(v) - 1.42)

    for v in [1.44, 1.48, 1.52, 1.56, 1.60]:
        x = px(v)
        line(x, 574, x, 713)
        label(x, 564, decimal(v, 2), 16, MUTE, False, "middle")
    for i, (key, name) in enumerate(
        [
            ("survey", "До уточнения"),
            ("chosen", "Повтор Ti − TA6V"),
            ("lab", "Повтор в лаборатории"),
        ]
    ):
        y = 598 + 48 * i
        color = SEA if key == "chosen" else INK
        lo, hi = map(Q, result(key)["outer"]["optical"][0]["ends"])
        label(40, y + 6, name, 19, color, key == "chosen")
        line(px(lo), y, px(hi), y, color, 5)
        for v in (lo, hi):
            svg.append(f'<circle cx="{px(v):.2f}" cy="{y}" r="6" fill="{color}"/>')
        label(1120, y + 6, interval(lo, hi), 18, color, key == "chosen", "end")
    line(40, 746, 1120, 746)
    label(
        40,
        785,
        "Синтетические данные с поправкой к заряду Солнца. Вверху показаны нижняя и верхняя оценки риска.",
        18,
        MUTE,
    )
    label(
        40,
        819,
        "Границы округлены наружу. Для повтора Ti − TA6V исходные границы до округления достижимы.",
        18,
        MUTE,
    )
    svg.append("</g></svg>")
    (folder / "resolution.svg").write_text("\n".join(svg) + "\n")


if __name__ == "__main__":
    draw(Path(sys.argv[1]))
