"""Study 038. Rank plans before observing the new source, then ablate its monitor."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(out):
    def read(key):
        return json.loads((out / (key + ".json")).read_text())

    before = read("plan")
    runs = {name: direction for name, _, direction, _ in before["input"]["runs"]}
    plan = before["plan"]
    ranks = []
    for t in plan["trials"]:
        bound = min(Q(item["threshold"]) for item in t["pairs"])
        if "ref1" in t["devices"]:
            ranks.append((bound, t["devices"][0]))
        else:
            assert bound == 0
    full = read("opened")["fits"]
    partial = read("controls")["without_reference"]
    navy, teal, muted, rust, grid = "#102e45", "#006c62", "#4b6475", "#aa4219", "#cfdae0"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="790" viewBox="0 0 1200 790" role="img" aria-labelledby="title desc">',
        '<title id="title">Какой опыт различит три класса отклика?</title>',
        '<desc id="desc">Для шести направлений показана граница ошибки с измерением второго отсчёта силы. Максимум 0,1935. Без контрольного отсчёта две модели описывают новые данные точно.</desc>',
        '<rect width="1200" height="790" fill="#f7fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=18, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def rect(x, y, w, h, color):
        svg.append(
            f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" fill="{color}"/>'
        )

    def fmt(x, n=4):
        return f"{float(x):.{n}f}".replace(".", ",") if x else "0"

    text(44, 43, "PHYSICS CAS    /    038     •     СИНТЕТИЧЕСКИЙ ОПЫТ", 16, teal, 700)
    text(44, 91, "Какой опыт различит три класса отклика?", 35, navy, 700)
    text(
        44,
        127,
        "Гарантия действует при ошибке каждого отсчёта строго ниже показанного порога.",
        21,
        muted,
    )
    text(44, 185, "Направление силы", 18, navy, 700)
    text(300, 185, "При измерении второго отсчёта импульса", 18, navy, 700)
    for i in range(5):
        x = 300 + i * 186
        rect(x, 201, 1, 276, grid)
        text(x, 505, fmt(i / 20, 2), 17, muted, 400, "middle")
    for i, (value, label) in enumerate(sorted(ranks, reverse=True)):
        y = 225 + 45 * i
        w = float(value) * 3720
        c = teal if i == 0 else "#557890"
        text(
            44,
            y + 6,
            ("(" + ",  ".join(runs[label]) + ")").replace("-", "−"),
            21,
            navy,
            700 if i == 0 else 400,
        )
        rect(300, y - 12, w, 24, c)
        text(314 + w, y + 6, fmt(value), 19, c, 700)
    text(
        44,
        552,
        f"У остальных {len(plan['trials']) - len(ranks)} планов порог равен нулю. Две модели могут дать одинаковые показания.",
        20,
        rust,
    )
    rect(0, 582, 1200, 208, navy)
    text(44, 626, "После нового запуска", 25, "white", 700)
    text(44, 660, "Минимальная ошибка", 18, "#c4d9e4")
    text(44, 688, "для каждой гипотезы", 18, "#c4d9e4")
    text(44, 742, "Допуск " + fmt(Q(before["input"]["error"])), 19, "#a4f0d6", 700)
    for x, name in [(795, "Без контроля"), (1117, "С контролем")]:
        text(x, 625, name, 18, "#c4d9e4", 700, "end")
    for i, (key, label) in enumerate(
        [("direct", "Прямая связь / смесь"), ("hidden1", "Посредник 1"), ("hidden2", "Посредник 2")]
    ):
        y = 665 + i * 39
        text(386, y, label, 19, "white")
        for x, data in [(795, partial), (1117, full)]:
            val = Q(data[key]["error"])
            text(x, y, fmt(val), 21, "#a4f0d6" if not val else "white", 700, "end")
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    write_file(args.out / "comparison.svg", chart(args.out))
