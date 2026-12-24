"""Compare actual coefficients of the right-pulse centroid on a held-out drive."""

import json
import sys
from pathlib import Path

from physics_cas.lab import write_file

from .extend_figure import GRID, INK, MUTE, PAPER, RED, SEA, value


def draw(data):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Два коэффициента задержки встречного импульса на электрическом фоне</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial,sans-serif">',
    ]

    def text(x, y, s, size=18, col=INK, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" font-weight="{700 if bold else 400}" fill="{col}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, xx, yy, color, width):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{xx:.2f} {yy:.2f}" stroke="{color}" stroke-width="{width}"/>'
        )

    text(52, 60, "Как меняется задержка при столкновении волн", 35, INK, True)
    text(
        52,
        102,
        "Электрический фон 1/8   ·   амплитуды λ и λ/2   ·   время в тысячных долях длительности импульса",
        21,
        MUTE,
    )
    for col, order, name, lo, hi, ticks in (
        (0, "2", "При λ²", 0, 2.5, [0, 1, 2]),
        (1, "6", "При λ⁶", -8, 8, [-8, -4, 0, 4, 8]),
    ):
        left = 138 + 556 * col

        def xpos(t, left=left, lo=lo, hi=hi):
            return left + 406 * (t - lo) / (hi - lo)

        text(left, 176, name, 26, INK, True)
        for t in ticks:
            x = xpos(t)
            line(x, 211, x, 498, INK if t == 0 else GRID, 1.5)
            text(x, 527, str(t), 18, MUTE, False, "middle")
        for k in range(3):
            y = 261 + 93 * k
            z = 1000 * value(data["models"][str(k)]["signal"]["right"]["delay"][order])
            x = xpos(z)
            color = SEA if z > 0 else RED
            text(left - 23, y + 7, f"κ = {k}", 20, INK, False, "end")
            line(xpos(0), y, x, y, color, 5)
            svg.append(f'<circle cx="{x:.2f}" cy="{y}" r="7" fill="{color}"/>')
            text(x, y - 18, f"{z:+.5f}".replace(".", ","), 20, color, True, "middle")
    line(52, 560, 1148, 560, GRID, 1)
    text(
        52,
        602,
        "При κ = 1 ведущая задержка положительна. Поправка шестого порядка остаётся отрицательной.",
        21,
        INK,
        True,
    )
    text(
        52,
        635,
        "Синтетические данные для правой волны. Коэффициент при λ⁴ равен нулю во всех трёх случаях.",
        18,
        MUTE,
    )
    return "\n".join(svg + ["</g></svg>\n"])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write_file(folder / "delay.svg", draw(json.loads((folder / "controls.json").read_text())))
