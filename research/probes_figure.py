"""Regenerate the comparison panel in study 026 from published rational results."""

import json
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]


def figure():
    path = ROOT / "reports/probes"
    doc = json.loads((path / "pion.json").read_text())
    calc = json.loads((path / "controls.json").read_text())["differentiation"]
    spec = doc["input"]["probes"]
    x = spec["link"]["holdout"][0]
    (data,) = [r for r in spec["samples"] if r[0] == x]
    navy, blue, red, green = "#132d48", "#185a9d", "#b33b26", "#007266"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="540" viewBox="0 0 1140 540" role="img">',
        "<title>Проверка формулы со второй производной</title>",
        "<desc>Прогноз попадает в полосу Jefferson Lab. Верхняя граница квадрата радиуса ниже полосы NA7. Повторная подгонка использует оба результата.</desc>",
        '<rect width="1140" height="540" fill="#f5f8fb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=17, color=navy, weight=400, anchor="start"):
        out.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{color}">{escape(s)}</text>'
        )

    def line(x, y, xx, yy, color, width=1):
        out.append(
            f'<path d="M{x} {y} L{xx} {yy}" fill="none" stroke="{color}" stroke-width="{width}"/>'
        )

    def num(v, n=5):
        return f"{float(F(v)):.{n}f}".replace(".", ",")

    text(36, 48, "Одна формула, две проверки", 30, weight=700)
    text(
        36,
        80,
        "Точка при 2,45 ГэВ² и радиус не участвовали в выборе первой пары коэффициентов.",
        19,
    )
    for panel, (title, left, right, limits, name, attr) in enumerate(
        [
            ("F при Q² = 2,45 ГэВ²", 145, 195, data[3:5], "Jefferson Lab", "prediction"),
            (
                "Средний квадрат радиуса, фм²",
                405,
                455,
                spec["link"]["slope"][1:],
                "NA7",
                "radius_squared",
            ),
        ]
    ):
        base = 24 + 556 * panel
        lo, hi = map(F, limits)

        def at(x, base=base, left=left, right=right):
            return round(base + 38 + 458 * (1000 * float(F(x)) - left) / (right - left), 2)

        out.append(f'<rect x="{base}" y="109" width="536" height="350" rx="14" fill="white"/>')
        text(base + 28, 149, title, 22, weight=700)
        text(base + 29, 184, name, 17, blue, 700)
        text(base + 506, 184, num(lo, 4) + " – " + num(hi, 4), 17, blue, 700, "end")
        out.append(
            f'<rect x="{at(lo)}" y="202" width="{at(hi) - at(lo):.2f}" height="195" fill="#dcecfb"/>'
        )
        line(at(lo), 202, at(hi), 202, blue, 4)
        for kind, label, y, color in [
            ("second", "Прогноз", 267, red),
            ("refit", "Повторный подбор", 374, green),
        ]:
            value = calc[kind][attr]
            v = F(value[-1] if not panel else value)
            text(base + 29, y - 17, label, 17, color, 700)
            text(base + 506, y - 17, num(v), 17, color, 700, "end")
            line(base + 38, y, base + 496, y, "#afbecb")
            out.append(
                f'<circle cx="{at(v)}" cy="{y}" r="7" fill="{color}" stroke="white" stroke-width="2"/>'
            )
        if panel:
            end = at(calc["upper"])
            line(base + 38, 298, end, 298, red, 2)
            line(end, 291, end, 305, red, 3)
            limit = F(ceil(100000 * F(calc["upper"])), 100000)
            text(end + 9, 304, "предел " + num(limit), 16, red, 700)
        for z in range(left, right + 1, 10):
            pos = at(F(z, 1000))
            line(pos, 400, pos, 407, navy)
            text(pos, 432, num(F(z, 1000), 3), 15, anchor="middle")
    text(
        36,
        491,
        "Голубая полоса показывает принятый допуск каждого опыта. Предел справа учитывает изменение",
        17,
    )
    text(
        36, 516, "масс при фиксированных коэффициентах. Повторный подбор использует все данные.", 17
    )
    return "\n".join([*out, "</g></svg>", ""])


if __name__ == "__main__":
    (ROOT / "reports/probes/comparison.svg").write_text(figure())
