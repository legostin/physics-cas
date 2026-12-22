"""Project the measured H/D contrast bands onto a continuous mass exponent."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab
from physics_cas.repair_models import check


def bracket(base, target):
    # Locate log_base(target) on a 0.001 grid without evaluating logarithms.
    lo, hi = -2000, 3000
    t = target**1000
    check(base > 1 and base**lo < t < base**hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if base**mid < t:
            lo = mid
        else:
            hi = mid
    return [str(Q(k, 1000)) for k in (lo, hi)]


def powers(report):
    groups = {"HP": [], "HD": [], "DD": []}
    ratios = set()
    for g in report["input"]["series"]:
        lower, upper = g["rows"]
        n, j, mu, lo, dl = map(Q, lower[1:])
        k, t, m, hi, dh = map(Q, upper[1:])
        name = g["name"][:2]
        check(
            g["offset"]
            and n == k
            and j + 1 == t
            and mu == m
            and j == (Q(1, 2) if name == "HP" else Q(3, 2))
        )
        check(mu == 1 if name[0] == "H" else mu > 1)
        if mu > 1:
            ratios.add(mu)
        groups[name].append(((hi - lo - dl - dh) * n**3, (hi - lo + dl + dh) * n**3))
    (mu,) = ratios
    common = {
        k: (max(l for l, _ in pairs), min(h for _, h in pairs)) for k, pairs in groups.items()
    }
    check(all(0 < l <= h for l, h in common.values()))
    (a, b), (c, d), (e, f) = common["HP"], common["HD"], common["DD"]
    # For all admissible H data every D/P ratio is realized by a shift s>=0.
    check(Q(1, 5) <= c / b <= d / a < 1)
    result = {"mu": str(mu), "scaled": {k: list(map(str, v)) for k, v in common.items()}}
    for name, (lo, hi) in [("half", (max(a / 3, c), min(b / 3, d))), ("free", (c, d))]:
        check(lo <= hi)
        bounds = e / hi, f / lo
        result[name] = {
            "factor": list(map(str, bounds)),
            "integer": [p for p in range(-2, 4) if bounds[0] <= mu**p <= bounds[1]],
            "exponent_brackets": [bracket(mu, z) for z in bounds],
        }
    check(result["half"]["integer"] == [1] and result["free"]["integer"] == [0, 1, 2])
    return result


def chart(report, r):
    navy, muted, teal, grid = "#142b43", "#455e76", "#006e65", "#d4dee6"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img" aria-labelledby="title desc">',
        '<title id="title">Расщепление 8D в дейтерии и показатель массы</title>',
        '<desc id="desc">При сдвиге 1/2 подходит одна из шести целых степеней. При свободном сдвиге подходят три. Допустимые вещественные степени образуют интервалы.</desc>',
        '<rect width="1200" height="615" fill="#f6f9fb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=17, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(a, b, c, d, color=grid, width=1):
        svg.append(
            f'<path d="M{a:.2f} {b} L{c:.2f} {d}" stroke="{color}" stroke-width="{width}" />'
        )

    def dot(x, y, color, radius=6):
        svg.append(f'<circle cx="{x:.2f}" cy="{y}" r="{radius}" fill="{color}"/>')

    def left(x):
        return 102 + (float(x) - 57090) * 5

    def right(x):
        return 665 + (float(x) + 1) * 114

    def fmt(x):
        return f"{x:.3f}".replace(".", ",").replace("-", "−")

    text(40, 37, "PHYSICS CAS     /     032     •     СПЕКТРОСКОПИЯ", 15, teal, 700)
    text(40, 81, "Какую степень приведённой массы допускают измерения?", 32, navy, 700)
    line(40, 105, 1160, 105)
    line(615, 135, 615, 516)
    text(40, 148, "Прогноз для дейтерия, уровень 8D", 23, navy, 700)
    text(40, 177, "Заранее зафиксированные коэффициенты при s = ½", 16, muted)
    text(650, 148, "Диапазон p по всем шести парам", 23, navy, 700)
    text(650, 177, "Сплошная линия показывает допустимые степени", 16, muted)
    models = report["models"]
    l, h = map(Q, models[0]["predictions"][1]["observed"])
    svg.append(
        f'<rect x="{left(l):.2f}" y="200" width="{left(h) - left(l):.2f}" height="260" fill="#bfebe1"/>'
    )
    for x in range(57100, 57181, 20):
        line(left(x), 200, left(x), 460)
        text(left(x), 485, f"{x:,}".replace(",", " "), 15, muted, anchor="middle")
    for i, m in enumerate(models):
        y = 218 + i * 45
        pred = m["predictions"][1]
        check(pred["name"] == "DD8.A15-DD8.A14")
        hit = pred["hits"]
        color = teal if hit else muted
        text(40, y + 6, f"p = {i - 2}".replace("-", "−"), 16, color, 700 if hit else 400)
        line(102, y, 582, y, grid)
        dot(left(Q(pred["frozen"])), y, color, 8 if hit else 5)
    text(581, 513, "кГц", 16, muted, anchor="end")
    for p in range(-1, 4):
        line(right(p), 200, right(p), 460)
        text(right(p), 485, str(p).replace("-", "−"), 16, muted, anchor="middle")
    for name, y, caption in [("half", 269, "При s = ½"), ("free", 396, "Свободный s ≥ 0")]:
        a, b = r[name]["exponent_brackets"]
        low, high = float(Q(a[0])), float(Q(b[1]))
        text(665, y - 36, caption, 18, navy, 700)
        text(1121, y - 36, fmt(low) + " … " + fmt(high), 18, teal, 700, "end")
        line(right(low), y, right(high), y, teal, 6)
        for x in (low, high):
            line(right(x), y - 10, right(x), y + 10, teal, 3)
        for p in r[name]["integer"]:
            dot(right(p), y, navy, 8)
            dot(right(p), y, "white", 3)
    text(1121, 513, "p", 16, muted, anchor="end")
    line(40, 533, 1160, 533)
    text(40, 564, "Зелёная полоса — измеренные 57 147,7 ± 12,2 кГц.", 17, teal, 700)
    text(650, 564, "Точки — допустимые целые p. Края округлены наружу.", 16, muted)
    text(
        40,
        595,
        "CODATA 2022, таблица XI. Погрешности заданы как жёсткие границы. Общий вид поправки — C μᵖ / [n³ (j + s)].",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    dest = parser.parse_args().output
    report = json.loads((dest / "doublets.json").read_text())
    result = powers(report)
    lab.write_file(dest / "powers.json", lab.encode(result))
    lab.write_file(dest / "comparison.svg", chart(report, result))
