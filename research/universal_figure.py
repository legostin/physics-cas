"""Rebuild the study 030 comparison. Floats only set plot coordinates."""

import json
from fractions import Fraction as Q
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1] / "reports/universal"


def figure():
    r = json.loads((ROOT / "rotation.json").read_text())
    controls = json.loads((ROOT / "controls.json").read_text())
    count = controls["train"] + controls["test"]
    law = r["laws"][r["selection"]["shared"]["winner"]]
    shapes = {m: s["size"] for m, s in r["shapes"].items()}
    q = r["input"]["factor"]
    sensitivity = controls["shape_sensitivity"] | {q: shapes}
    del sensitivity["expanded"]
    ink = "#15324b"
    muted = "#466078"
    teal = "#006c5c"
    blue = "#375ab1"
    red = "#a54e26"
    grid = "#dbe5eb"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="615" viewBox="0 0 1200 615" role="img">',
        "<title>Проверка общей зависимости ускорений на галактиках SPARC</title>",
        "<desc>Максимальное число целиком совместимых галактик при разных калибровках и допусках. Обе панели показывают оптимизацию на всей выборке.</desc>",
        '<rect width="1200" height="615" fill="#f1f6f8"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, value, size=17, color=ink, bold=False, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{700 if bold else 400}" fill="{color}" text-anchor="{anchor}">{escape(str(value))}</text>'
        )

    def line(x, y, x2, y2, color=grid, w=1):
        svg.append(
            f'<line x1="{x}" y1="{y}" x2="{x2}" y2="{y2}" stroke="{color}" stroke-width="{w}"/>'
        )

    def bar(x, y, w, h, c):
        svg.append(f'<rect x="{x}" y="{y}" width="{w:.2f}" height="{h}" rx="3" fill="{c}"/>')

    text(34, 47, "Сколько галактик согласуются с одной зависимостью?", 31, ink, True)
    text(
        35,
        81,
        f"SPARC   /   {count} галактики   /   {controls['rows']} радиусов     •     Для каждой галактики должны подходить все её радиусы.",
        19,
        muted,
    )
    bar(28, 111, 556, 427, "white")
    bar(606, 111, 566, 427, "white")
    text(51, 149, "Как влияет калибровка", 23, ink, True)
    text(51, 180, "Общий C в формуле y² − xy = Cx, множитель 1,25", 18, muted)
    bars = [
        ("Без поправок", law["fixed"]["joint"], blue),
        ("Одна поправка на галактику", law["shared"]["joint"], teal),
        ("Отдельная поправка на каждый радиус", law["independent"]["joint"], red),
        ("Любая неубывающая функция*", shapes["monotone"], teal),
    ]
    for j, (label, n, c) in enumerate(bars):
        y = 220 + j * 75
        text(51, y, label, 18)
        text(558, y, f"{n} / {count}", 18, c, True, "end")
        bar(51, y + 10, 507, 14, "#eaf0f4")
        bar(51, y + 10, 507 * n / count, 14, c)
    text(51, 508, "* С одной поправкой на галактику.", 16, muted)
    text(631, 149, "Как влияет допуск", 23, ink, True)
    text(631, 180, "Одна поправка на галактику при каждом допуске", 18, muted)
    for x, c, label in ((632, teal, "Неубывающая"), (845, blue, "С ограничениями*")):
        line(x, 214, x + 24, 214, c, 4)
        text(x + 32, 220, label, 17, c)
    for n in (0, 40, 80, 120):
        y = 440 - 1.52 * n
        line(686, y, 1130, y)
        text(671, y + 5, n, 15, muted, False, "end")
    for name in sorted(sensitivity, key=Q):
        x = 686 + 875 * (float(Q(name)) - 1)
        text(
            x,
            465,
            {"4/3": "4/3"}.get(name, str(float(Q(name))).replace(".", ",")),
            16,
            muted,
            False,
            "middle",
        )
        line(x, 439, x, 249)
        for mode, c, offset in (("monotone", teal, -12), ("baseline", blue, 23)):
            n = sensitivity[name][mode]
            y = 440 - 1.52 * n
            center = x + (-6 if mode == "monotone" else 6)
            svg.append(
                f'<circle cx="{center}" cy="{y}" r="5" fill="{c}" stroke="#fff" stroke-width="1.4"/>'
            )
            text(center, y + offset, n, 16, c, True, "middle")
    text(909, 495, "Множитель допуска", 16, muted, False, "middle")
    text(631, 519, "* Дополнительно y ≥ x и отношение y/x не растёт.", 16, muted)
    text(
        35,
        582,
        "Показаны максимумы на всей выборке. Перенос с фиксированным C проверяется отдельно.",
        19,
        ink,
    )
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    (ROOT / "comparison.svg").write_text(figure())
