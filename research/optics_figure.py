"""All possible delay ratios for the selected probes, including reading errors."""

import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file
from physics_cas.products import Log


def chart(folder):
    data = json.loads((folder / "controls.json").read_text())["ratios"]
    inputs = json.loads((folder / "plan.json").read_text())["input"]
    points = inputs["points"]
    error = Log(Q(points["nxs"][1]) * Q(points["nzy"][1]))
    navy, teal, rust, blue, gray, linecolor = (
        "#122e45",
        "#007065",
        "#af451c",
        "#3956a0",
        "#425d72",
        "#c9d4de",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Три объяснения и одна пара измерений</title>',
        '<desc id="desc">Возможные отношения двух задержек образуют непересекающиеся отрезки. Контрольные отношения 0,8, 1,152 и две трети попадают в разные строки.</desc>',
        '<rect width="1200" height="790" fill="#f8fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=20, ink=navy, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" fill="{ink}">{s}</text>'
        )

    def line(x, y, a, b, ink=linecolor, width=1):
        svg.append(f'<path d="M{x} {y} L{a} {b}" stroke="{ink}" stroke-width="{width}"/>')

    def X(v):
        return round(664 + 466 * math.log2(v), 2)

    def number(t):
        v, n = t.show()
        return float(Q(v)) ** (1 / n)

    text(53, 48, "PHYSICS CAS     /     044     ·     СИНТЕТИЧЕСКИЙ ОПЫТ", 17, teal, True)
    text(50, 108, "Две задержки различают три модели", 43, navy, True)
    text(
        53,
        155,
        "По отдельности каждая задержка может быть любой. Их отношение ограничено измерениями отражения.",
        20,
        gray,
    )
    line(53, 185, 1147, 185)
    text(53, 235, "Допустимые отношения  Nzy / Nxs", 25, navy, True)
    text(1147, 234, "●   Контрольные показания", 18, gray, False, "end")
    for v in (0.5, 0.6, 0.7, 0.8, 0.9, 1, 1.2, 1.4, 1.6, 1.8, 2):
        x = X(v)
        line(x, 268, x, 566, navy if v == 1 else linecolor)
        text(x, 598, str(v).replace(".", ","), 17, gray, False, "middle")
    for j, (key, title, color) in enumerate(
        (
            ("common", "Общий", teal),
            ("electric", "Электрический", rust),
            ("magnetic", "Магнитный", blue),
        )
    ):
        y = 331 + 96 * j
        text(53, y + 6, title, 18, color, True)
        line(198, y, 1130, y)
        seen = set()
        for a, b in data["branches"][key]:
            x, u = X(number(Log.parse(a) - error)), X(number(Log.parse(b) + error))
            if (x, u) in seen:
                continue
            seen.add((x, u))
            line(x, y, u, y, color, 16)
        observed = json.loads((folder / (key + ".json")).read_text())["input"]["opened"]
        v = Q(observed["nzy"]) / Q(observed["nxs"])
        x = X(float(v))
        assert any(a <= x <= b for a, b in seen)
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="7" stroke="{color}" stroke-width="4" fill="white"/>'
        )
        text(
            x,
            y - 23,
            "⅔" if v == Q(2, 3) else str(float(v)).replace(".", ","),
            20,
            color,
            True,
            "middle",
        )
    text(
        666,
        639,
        "Отношение времени прохождения на единицу длины, логарифмическая шкала",
        18,
        gray,
        False,
        "middle",
    )
    line(53, 670, 1147, 670)
    text(
        53,
        717,
        "В расчёт включены восемь вариантов знаков отражения и ошибка каждой пробы в пределах множителя 1,01.",
        20,
        navy,
    )
    threshold = number(Log.parse(data["threshold"]))
    value = f"{threshold:.6f}".replace(".", ",")
    text(
        53,
        757,
        f"При множителе около {value} два диапазона впервые соприкасаются. Гарантия различимости исчезает.",
        20,
        navy,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    out = Path(sys.argv[1])
    write_file(out / "comparison.svg", chart(out))
