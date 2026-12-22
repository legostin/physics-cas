"""Study 037. Error bounds vs window offset and held-out fine-grid residuals."""

import argparse
import json
from fractions import Fraction as Q
from math import log10
from pathlib import Path

from physics_cas.lab import write_file
from physics_cas.passive_wave import run


def chart(out):
    sweep = json.loads((out / "sweep.json").read_text())
    data = json.loads((out / "dense.json").read_text())
    sel = [r for r in sweep if 0 <= r["tick"] <= 8]
    navy, teal, muted, rust, grid = "#102e45", "#006c62", "#4b6475", "#ab431f", "#cfdae0"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">GW150914. Ошибка приближения одной затухающей модой</title>',
        '<desc id="desc">Модельная волна проходит проверку на частой сетке со сдвигом шесть шагов. На записях детекторов нижняя граница ошибки выше допуска во всех показанных окнах.</desc>',
        '<rect width="1200" height="790" fill="#f7fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=17, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, w=1):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{color}" stroke-width="{w}"/>'
        )

    def dot(x, y, col, r):
        svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{col}"/>')

    def fmt(v):
        return str(v).replace(".", ",")

    def place(x):
        return 165 + 89 * x

    def ordinate(v):
        return 423 - 118 * log10(float(v) / 0.01)

    text(39, 39, "PHYSICS CAS    /    037     +     GW150914     /     GWOSC", 15, teal, 700)
    text(38, 88, "Где одной затухающей моды достаточно?", 37, navy, 700)
    text(
        40,
        124,
        "Ошибка по 12 отсчётам в единицах 10⁻²¹. Каждое окно начинается на шаг позже предыдущего.",
        19,
        muted,
    )
    line(40, 150, 1160, 150)
    text(40, 180, "Максимальная абсолютная ошибка", 18, navy, 700)
    text(1160, 180, "Логарифмическая шкала", 16, muted, 400, "end")
    for v in (0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002):
        y = ordinate(v)
        line(113, y, 935, y, rust if v == 0.01 else grid, 1.8 if v == 0.01 else 1)
        text(96, y + 6, fmt(v), 16, rust if v == 0.01 else muted, 400, "end")
    for r in sel:
        k = r["tick"]
        x = place(k)
        lower = ordinate(Q(r["lower"]))
        if r["channels"] == ["NR"]:
            upper = ordinate(Q(r["upper"]))
            line(x, lower, x, upper, teal, 5)
            for y in (lower, upper):
                line(x - 10, y, x + 10, y, teal, 3)
            dot(x + 17, ordinate(Q(r["forecast"])), navy, 5)
            text(x, 539, k, 18, navy, 700, "middle")
        else:
            dot(x, lower, rust, 5)
    dot(965, 245, rust, 5)
    text(982, 251, "H1 и L1", 18, rust, 700)
    text(959, 276, "Нижняя граница", 16, muted)
    line(965, 301, 965, 321, teal, 5)
    text(982, 317, "Расчётная волна", 18, teal, 700)
    text(959, 342, "От нижней границы", 16, muted)
    text(959, 365, "до найденной ошибки", 16, muted)
    text(959, 429, "Допуск 0,01", 18, rust, 700)
    dot(965, 468, navy, 5)
    text(982, 474, "Прогноз волны", 18, navy, 700)
    text(959, 499, "4 следующих отсчёта", 16, muted)
    text(
        522, 568, "Сдвиг окна от пика расчётной волны в шагах по 0,977 мс", 17, muted, 400, "middle"
    )
    line(40, 589, 1160, 589)
    text(40, 626, "Сдвиг 6   /   Проверка всех 256 точек расчётной волны", 23, navy, 700)
    vals = list(map(Q, data["input"]["fine"]["series"]["NR"]))
    par = list(map(Q, data["wave"]["fine"]["parameters"]))
    ys = run(par, 0, len(vals))[0]
    x0, x1 = 113, 1158
    pivot = x0 + (x1 - x0) * 192 / 256
    svg.append(f'<rect x="{pivot}" y="649" width="{x1 - pivot}" height="79" fill="#dceded"/>')
    for v, y in [(0.01, 649), (0, 689), (-0.01, 729)]:
        text(96, y + 5, fmt(v), 15, muted, 400, "end")
        line(x0, y, x1, y, grid if v == 0 else rust)
    pts = " ".join(
        f"{x0 + (i + 0.5) * (x1 - x0) / 256:.2f},{689 - 4000 * float(v - y):.2f}"
        for i, (v, y) in enumerate(zip(vals, ys, strict=True))
    )
    svg.append(f'<polyline points="{pts}" fill="none" stroke="{teal}" stroke-width="2.5"/>')
    text(114, 763, "Остатки на 192 точках     ·     Для подбора использованы 12", 17, muted)
    text(pivot + 12, 763, "64 точки прогноза", 17, teal, 700)
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    write_file(args.out / "comparison.svg", chart(args.out))
