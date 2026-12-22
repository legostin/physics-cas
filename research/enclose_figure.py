"""Study 039. Residuals at the admissible endpoints for both families."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(out):
    navy, teal, muted, rust, grid = "#112f44", "#006c62", "#4b6475", "#aa4219", "#ccd9df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Проверка двух законов по 12 расстояниям DESI DR2</title>',
        '<desc id="desc">Отклонения от наблюдений в единицах табличных погрешностей. Верхние границы минимального допуска равны 1,44802 и 1,97842.</desc>',
        '<rect width="1200" height="790" fill="#f7fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, n=18, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{n}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def rect(x, y, w, h, color):
        svg.append(
            f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" fill="{color}"/>'
        )

    def mark(x, y, radial):
        if radial:
            svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="7" fill="{teal}"/>')
        else:
            rect(x - 6, y - 6, 12, 12, rust)

    text(42, 42, "PHYSICS CAS    /    039     •     DESI DR2    /    ТАБЛИЦА IV", 16, teal, 700)
    text(42, 89, "Какие расстояния труднее всего объяснить?", 34, navy, 700)
    text(42, 130, "Прогноз минус наблюдение, в единицах опубликованной погрешности", 21, muted)
    mark(51, 172, True)
    text(70, 179, "Радиальное расстояние", 19, teal, 700)
    mark(388, 172, False)
    text(408, 179, "Поперечное расстояние", 19, rust, 700)
    rect(740, 160, 25, 24, "#dcebe7")
    text(778, 179, "Исходный допуск от −1 до +1", 19, muted)
    text(43, 242, "z", 21, muted, 700)
    for key, label, origin in [
        ("joint", "A + B (1 + z)³", 370),
        ("alternative", "A (1 + z) + B (1 + z)⁴", 905),
    ]:
        r = json.loads((out / (key + ".json")).read_text())
        result = r["bracket"]
        t = next(row for row in result["upper"]["trials"] if row["status"] == "witness")
        a, b = [float(Q(v)) for v in t["coefficients"]]
        i, j = t["powers"]
        text(origin, 242, label, 24, navy, 700, "middle")
        rect(origin - 116, 265, 232, 336, "#dcebe7")
        for v in range(-2, 3):
            x = origin + 116 * v
            rect(x, 265, 1, 336, muted if v == 0 else grid)
            text(x, 631, f"{v:+}" if v else "0", 17, muted, 400, "middle")
        for k, (row, band) in enumerate(zip(r["input"]["distances"], t["distances"], strict=True)):
            z, m, e, v, h = map(float, row)
            radial = (100 / (a * (1 + z) ** i + b * (1 + z) ** j) ** 0.5 - v) / h
            transverse = (float(sum(map(Q, band)) / 2) - m) / e
            y = 293 + 56 * k
            if key == "joint":
                text(42, y + 6, row[0].replace(".", ","), 18, navy, 700)
            rect(origin - 232, y, 464, 1, grid)
            for value, is_radial, dy in [(radial, True, -7), (transverse, False, 7)]:
                x = origin + 116 * value
                rect(min(x, origin), y + dy - 1, abs(x - origin), 2, teal if is_radial else rust)
                mark(x, y + dy, is_radial)
        lo, hi = [float(Q(result[k]["factor"])) for k in ("lower", "upper")]
        text(origin, 687, f"{lo:.5f} &lt; k ≤ {hi:.5f}".replace(".", ","), 24, navy, 700, "middle")
    text(
        42,
        740,
        "k — наименьший общий множитель допусков. Показаны решения на верхних границах.",
        20,
        muted,
    )
    text(
        42,
        768,
        "Проверка по интервалам без ковариаций. Статистическая значимость не вычислялась.",
        18,
        muted,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    a = p.parse_args()
    write_file(a.out / "comparison.svg", chart(a.out))
