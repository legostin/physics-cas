"""Compatible directed graphs and first response derivatives in Study 036."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.lab import write_file


def chart(dest):
    def read(name):
        return json.loads((dest / (name + ".json")).read_text())

    series = [read(k) for k in ("source", "single", "both")]
    direct = series[-1]["forecasts"][1]["onset"]
    mediated = read("mediated")["forecasts"][0]["onset"]
    navy, teal, muted, rust, grid = "#102e45", "#006c62", "#496174", "#9c3d21", "#cbd9e0"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img" aria-labelledby="title desc">',
        '<title id="title">Какие связи допускают измерения?</title>',
        '<desc id="desc">Синтетическая проверка. При общем источнике возможны все четыре схемы. После измерения E остаются две, после измерения G только двусторонняя.</desc>',
        '<rect width="1200" height="615" fill="#f7fafb"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=18, color=navy, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, color=grid, width=1):
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}"/>')

    text(40, 40, "PHYSICS CAS    /    036     +     СИНТЕТИЧЕСКИЙ ОПЫТ", 15, teal, 700)
    text(39, 88, "Как две пробы выявили взаимное влияние полей", 37, navy, 700)
    text(
        41,
        124,
        "Первый опыт возбуждает одну общую моду. Затем меняем начальное состояние и измеряем E и G по очереди.",
        19,
        muted,
    )
    line(40, 147, 1160, 147)
    text(41, 188, "Возможные схемы", 19, muted)
    for i, name in enumerate(["Без связи", "E → G", "G → E", "E ⇄ G"]):
        text(41, 240 + 49 * i, name, 21, navy, 700)
    for j, title in enumerate(["Общий источник", "+ показание E", "+ показание G"]):
        x = 435 + 278 * j
        graphs = {tuple(g["edges"]): g["possible"] for g in series[j]["graphs"]}
        text(x, 188, title, 21, navy, 700, "middle")
        for i, edges in enumerate([(), ("A[G,E]",), ("A[E,G]",), ("A[E,G]", "A[G,E]")]):
            y = 233 + 49 * i
            if graphs[edges]:
                svg.append(
                    f'<rect x="{x - 122}" y="{y - 19}" width="244" height="38" rx="5" fill="#d6efe8"/>'
                )
                text(x, y + 6, "допустима", 18, teal, 700, "middle")
            else:
                text(x, y + 6, "исключена", 18, muted, 400, "middle")
        text(x, 440, str(sum(graphs.values())) + " из 4", 21, teal, 700, "middle")
    line(40, 461, 1160, 461)
    text(41, 501, "Отклик G при единичном смещении E из покоя", 23, navy, 700)
    for i, (name, item) in enumerate([("Прямая связь", direct), ("Через посредника Z", mediated)]):
        x = 41 + i * 560
        lo, hi = map(Q, item["derivative"])
        value = (
            str(lo)
            if lo == hi
            else f"от {float(lo):.3f} до {float(hi):.3f}".replace(".", ",").replace("-", "−")
        )
        text(x, 540, name, 19, teal if not i else rust, 700)
        text(x, 574, f"Первая ненулевая производная порядка {item['order']}  ·  {value}", 18, navy)
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    write_file(args.out / "comparison.svg", chart(args.out))
