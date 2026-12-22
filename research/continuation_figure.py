"""Render the two independent tests of study 028 from the exact reports."""

import json
from fractions import Fraction as Q
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1] / "reports/continuation"


def figure():
    trials = json.loads((ROOT / "pion.json").read_text())["continuation"]
    k = json.loads((ROOT / "physical.json").read_text())["kernel"]
    comp = k["comparison"]
    key = comp["selected"]
    pole = comp["monopole"][key]
    ink, muted, blue, teal, red = "#132a43", "#466077", "#305bad", "#007066", "#ae401e"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="562" viewBox="0 0 1180 562" role="img">',
        "<title>Два теста связи формфакторов пиона</title>",
        "<desc>Слева границы продолжения конформной модели. Справа прогноз для ядра четвёртой степени и чувствительность различий к данным DESY.</desc>",
        '<rect width="1180" height="562" fill="#f0f5f8"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def label(x, y, value, size=17, c=ink, bold=False, where="start"):
        out.append(
            f'<text x="{x}" y="{y}" text-anchor="{where}" fill="{c}" font-size="{size}" font-weight="{700 if bold else 400}">{escape(str(value))}</text>'
        )

    def rect(x, y, w, h, c, r=0):
        out.append(f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="{h}" fill="{c}" rx="{r}"/>')

    def num(v, count=3):
        return f"{float(Q(v)):.{count}f}".replace(".", ",")

    label(32, 48, "Формфакторы пиона", 32, ink, True)
    label(33, 81, "Два независимых расчёта   /   x = Q² в ГэВ²", 19, muted)
    for start in (24, 601):
        rect(start, 106, 555, 408, "white", 14)
    label(50, 148, "До какого x сохраняется связь?", 23, ink, True)
    label(50, 179, "Конформная аппроксимация при mπ = 169 МэВ", 17, muted)
    label(50, 220, "Оператор", 16, muted)
    label(535, 220, "Предел x", 16, muted, False, "end")

    def a(x):
        return 157 + 290 * float(Q(x)) / 3

    for i in range(4):
        rect(a(i), 236, 1, 113, "#dae5ed")
        label(a(i), 373, str(i), 16, muted, False, "middle")
    for i, law in enumerate(("S1/2 T3", "S2/3 T2")):
        end = trials[law]["extension"]["through"]
        y = 260 + i * 65
        label(49, y + 6, law, 18, ink, True)
        rect(a(0), y - 8, a(2) - a(0), 16, teal)
        rect(a(2), y - 8, a(end) - a(2), 16, blue)
        label(535, y + 6, num(end, 4), 18, ink, True, "end")
    rect(50, 399, 14, 14, teal)
    label(73, 412, "Область подгонки", 16, muted)
    rect(275, 399, 14, 14, blue)
    label(298, 412, "Экстраполяция", 16, muted)
    count = sum(p["fit"]["status"] == "WITNESS" for p in trials.values())
    label(
        50,
        455,
        f"На всём отрезке [0, 2] совместимы {count} из {len(trials)} связей.",
        18,
        ink,
        True,
    )
    label(50, 484, "Дальше допускается выпуклое продолжение F.", 16, muted)

    label(627, 148, "Что различает модели?", 23, ink, True)
    label(627, 179, f"Физическая масса пиона   /   A при x = {num(key, 1)}", 17, muted)

    def b(y):
        return 781 + 339 * (float(Q(y)) - 0.49) / 0.10

    for i in range(6):
        t = Q(49 + 2 * i, 100)
        rect(b(t), 211, 1, 157, "#dae5ed")
        label(b(t), 389, num(t, 2), 15, muted, False, "middle")
    for i, (title, bounds, c) in enumerate(
        (
            ("Ядро K", [k["predictions"][key][side]["outer"] for side in ("low", "high")], teal),
            ("Один полюс", pole["band"], blue),
        )
    ):
        l, r = map(b, bounds)
        y = 227 + 39 * i
        label(627, y + 5, title, 17, ink, True)
        rect(l, y - 7, r - l, 14, c, 2)
    for i, (row, title) in enumerate(
        zip(comp["omit_reading"][-2:], ("Без DESY 0,35", "Без DESY 0,70"), strict=True)
    ):
        x = b(row["models"][0]["predictions"][-1])
        y = 311 + 42 * i
        label(627, y + 5, title)
        out.append(f'<circle cx="{x:.2f}" cy="{y}" r="6" fill="{red}"/>')
        label(x + 15, y + 5, "пример для K", 16, red)
    label(
        627,
        425,
        f"Зазор с обеими точками ≥ {num(Q(int(Q(pole['gap']) * 10000), 10000), 4)}.",
        18,
        teal,
        True,
    )
    label(627, 455, "Когда исключаем любую из двух точек DESY,", 17, ink)
    label(627, 481, "прогноз может попасть в полосу одного полюса.", 17, ink)
    label(
        34,
        545,
        "Границы зависят от выбора модели и допусков. Показаны допустимые значения, без статистической интерпретации.",
        16,
        muted,
    )
    return "\n".join([*out, "</g>", "</svg>", ""])


if __name__ == "__main__":
    (ROOT / "comparison.svg").write_text(figure())
