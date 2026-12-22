"""Rebuild the study 031 diagram from published reports (float for drawing)."""

import json
from fractions import Fraction as Q
from pathlib import Path
from xml.sax.saxutils import escape

from physics_cas.bridge_models import Map, read

ROOT = Path(__file__).resolve().parents[1] / "reports/bridge"


def figure():
    a = json.loads((ROOT / "ambiguity.json").read_text())
    b = json.loads((ROOT / "exchange.json").read_text())
    d = read(a["input"]).domains[1]
    systems = read(b["input"]).domains[0]
    result = b["laws"][0]["transfer"]["rows"]
    teal, orange, blue, ink, muted, grid = (
        "#006c5c",
        "#af4421",
        "#3656a1",
        "#122e46",
        "#466078",
        "#d7e2eb",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img">',
        "<title>Два способа проверить общую формулу</title>",
        "<desc>Четыре варианта прогноза скорости различаются при независимом выборе обоих зарядов. Уточнённая симметрией формула частот не укладывается в выбранный допуск на двух измерениях позитрония.</desc>",
        '<rect width="1200" height="615" fill="#eff4f7"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, value, size=17, c=ink, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{700 if bold else 400}" fill="{c}" text-anchor="{anchor}">{escape(str(value))}</text>'
        )

    def line(x, y, u, v, c=grid, w=1):
        svg.append(f'<line x1="{x}" x2="{u}" y1="{y}" y2="{v}" stroke="{c}" stroke-width="{w}"/>')

    def box(x, y, w, h, c):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="4" fill="{c}"/>')

    def dot(x, y, c):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y}" r="6.5" fill="{c}" stroke="white" stroke-width="1.5"/>'
        )

    text(32, 47, "Где расходятся предсказания", 32, ink, True)
    text(
        33,
        82,
        "Physics CAS    /    031     •     Проверка общей зависимости в разных физических системах",
        19,
        muted,
    )
    box(26, 110, 559, 451, "white")
    box(604, 110, 570, 451, "white")
    text(48, 150, "Как различить четыре гипотезы", 23, ink, True)
    text(48, 185, "Модельные орбиты  /  прогноз квадрата скорости", 17, muted)
    text(48, 217, "Меняем q или Q", 16, muted)
    text(558, 217, "Вариантов", 16, muted, False, "end")
    for i, (row, label) in enumerate(
        zip(d.probes, ["Ни один", "Пробный", "Источника", "Оба"], strict=True)
    ):
        values = set()
        for law in a["laws"]:
            entry = law["maps"][d.name]
            m = Map(tuple((s, tuple(p)) for s, *p in entry["terms"]), entry["reciprocal"])
            values.add(Q(law["point"]) * row.kernel(law["exponent"]) * m.evaluate(row.values))
        y = 260 + 56 * i
        chosen = a["plan"]["selected"] == "electric." + row.name
        text(48, y + 6, label, 17, teal if chosen else ink, chosen)
        line(192, y, 488, y)
        for v in sorted(values):
            dot(192 + float(v) * 32, y, teal if chosen else blue)
        text(537, y + 6, len(values), 18, teal if chosen else ink, True, "middle")
    for i in (0, 2, 4, 6, 8):
        text(192 + 32 * i, 469, i, 16, muted, False, "middle")
    text(48, 508, "При изменении обоих зарядов получаем", 17, muted)
    text(48, 534, "четыре разных ответа. В модели v² = 9.", 17, teal, True)
    text(627, 150, "Перенос на атомные переходы", 23, ink, True)
    text(627, 185, "Прогноз с приведённой массой  /  отклонение, ppm", 17, muted)
    x0 = 809
    scale = 3.45
    box(x0 - 5 * scale, 216, 10 * scale, 232, "#d6f2eb")
    line(x0, 216, x0, 448, teal)
    for i, (label, row) in enumerate(
        zip(
            ["D   2 → 8", "H   1 → 3", "Mu   1 → 2", "Ps   1993", "Ps   2025*"],
            systems.test,
            strict=True,
        )
    ):
        y = 238 + 47 * i
        item = result["lines." + row.name]
        delta = float((2 * Q(item["predicted"]) / sum(row.y) - 1) * 10**6)
        text(627, y + 6, label, 17)
        line(775, y, 1100, y)
        c = teal if item["frozen"] else orange
        x = x0 + delta * scale
        line(x0, y, x, y, c, 3)
        dot(x, y, c)
        text(1152, y + 6, f"{delta:+.1f}".replace(".", ","), 17, c, True, "end")
    for n in (0, 20, 40, 60, 80):
        text(x0 + scale * n, 469, n, 16, muted, False, "middle")
    text(627, 508, "Зелёная полоса показывает допуск ±5 ppm.", 17, teal, True)
    text(627, 534, "* Год первой версии препринта о позитронии.", 16, muted)
    text(
        32,
        594,
        "Слева синтетический контроль. Справа частоты из публикаций без подгонки коэффициента на проверочных строках.",
        16,
        muted,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    (ROOT / "comparison.svg").write_text(figure())
