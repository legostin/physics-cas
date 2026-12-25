"""Plot rounded endpoints of the exact synthetic inverse problems in study 065."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA


def draw(folder):
    def result(name):
        return json.loads((folder / (name + ".json")).read_text())["inverse"]

    def decimal(x, n=5):
        return f"{float(x):.{n}f}".replace(".", ",")

    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1160 675">',
        "<title>Когда третий источник сужает прогноз часов</title>",
        f'<rect width="1160" height="675" fill="{PAPER}"/>',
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

    def px(x):
        return 330 + 2800 * (float(x) - 1.4)

    label(40, 54, "Что добавляет третий источник гравитационного поля", 31, INK, True)
    label(
        40,
        91,
        "Синтетические точные показания. Линия показывает все допустимые отклики часов, точка — единственный ответ.",
        18,
        MUTE,
    )
    label(40, 144, "Модель и число источников", 18, INK, True)
    label(1120, 144, "Прогноз для 10¹² kα", 18, INK, True, "end")
    for i in range(5):
        x = Q(28 + i, 20)
        line(px(x), 189, px(x), 407)
        label(px(x), 177, decimal(x, 2), 16, MUTE, False, "middle")
    for i, (key, title, color) in enumerate(
        [
            ("normal", "Общая формула · 2", INK),
            ("control", "Общая формула · 3", INK),
            ("before", "Поправка Солнца · 2", SEA),
            ("after", "Поправка Солнца · 3", SEA),
        ]
    ):
        lo, hi = map(Q, result(key)["ranges"]["optical"][0]["ends"])
        y = 214 + 55 * i
        label(40, y + 7, title, 19, color, True)
        if lo != hi:
            line(px(lo), y, px(hi), y, color, 5)
        for v in sorted({lo, hi}):
            svg.append(f'<circle cx="{px(v):.2f}" cy="{y}" r="7" fill="{color}"/>')
        label(
            1120,
            y + 7,
            decimal(lo) if lo == hi else decimal(lo) + " … " + decimal(hi),
            18,
            color,
            True,
            "end",
        )
    line(40, 440, 1120, 440)
    label(40, 486, "При какой погрешности третья проба полезна", 24, INK, True)
    trial = result("precise")["resolution"]["optical"]["probes"]["labTi"]
    coarse = result("before")["resolution"]["optical"]["probes"]["labTi"]
    label(
        40,
        530,
        "В модели с поправкой полуширина по η должна быть меньше "
        + decimal(Q(trial["threshold"]) * 10**6, 3)
        + " × 10⁻²¹.",
        20,
        RED,
        True,
    )
    label(
        40,
        570,
        "При полуширине 10⁻²¹ гарантированный радиус меняется с "
        + decimal(Q(coarse["radius"]))
        + " до "
        + decimal(Q(trial["radius"]))
        + ".",
        19,
        INK,
    )
    label(
        40,
        622,
        "Для первых шести сравнений ошибки приняты равными нулю. Поправка к солнечному заряду задана условно.",
        17,
        MUTE,
    )
    label(
        40,
        649,
        "Порог относится к этому набору данных. Это не оценка чувствительности действующей установки.",
        17,
        MUTE,
    )
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    root = Path(sys.argv[1])
    (root / "resolution.svg").write_text(draw(root))
