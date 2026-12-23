"""Full-power transfer and a perturbed-background control, from recorded data."""

import json
import sys
from pathlib import Path

from physics_cas.lab import write_file

INK, GRAY, SEA, RED, PAPER, GRID = "#162e43", "#4a6571", "#006b66", "#c0422f", "#fbfcf9", "#d9e2e3"


def draw(data):
    a, b, est = data["given"], data["test"], data["predicted"]
    trial = data["control"]
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 660" width="1200" height="660">',
        "<title>Прогноз потока для второго канала и ошибка при изменении заряда</title>",
        f'<rect width="1200" height="660" fill="{PAPER}"/>',
        '<g font-family="Arial, sans-serif">',
    ]

    def label(x, y, s, size=17, col=INK, bold=False, align="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" font-weight="{700 if bold else 400}" text-anchor="{align}">{s}</text>'
        )

    def line(x, y, u, v, col=GRID, w=1):
        svg.append(
            f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke-width="{w}" stroke="{col}"/>'
        )

    def dot(x, y):
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5" stroke="{RED}" stroke-width="3" fill="{PAPER}"/>'
        )

    def fmt(x, n):
        return f"{float(x):.{n}f}".replace(".", ",")

    label(48, 45, "PHYSICS CAS    /    049      •      СВЯЗАННЫЕ ПОЛЯ", 15, SEA, True)
    label(46, 95, "Один канал предсказывает другой", 39, INK, True)
    label(
        48,
        133,
        "Доля потока, прошедшая через барьер, при Ω = 0,8. Приёмник собирает оба выхода без измерения фазы.",
        19,
        GRAY,
    )
    line(48, 161, 1152, 161)
    label(48, 202, "Восемь угловых уровней при q = 1", 23, INK, True)
    label(780, 202, "Проверка чувствительности", 23, INK, True)
    for x, col, txt in [(52, GRAY, "Вход A"), (183, SEA, "Прогноз B")]:
        line(x, 239, x + 25, 239, col, 8)
        label(x + 36, 245, txt)
    dot(365, 239)
    label(382, 245, "Прямой расчёт B")
    label(780, 244, "Заряд изменён, формула сохранена", 17, GRAY)
    label(780, 272, "q = 2575 / 2601. Ошибка B в п. п.", 17, GRAY)
    for j in range(5):
        y = 531 - 61 * j
        line(101, y, 708, y)
        label(88, y + 5, fmt(j / 4, 2), 15, GRAY, False, "end")
    for j in range(1, 9):
        x = 68 + 76 * j
        v = float(a[f"l{j}.a"])
        line(x - 10, 531, x - 10, 531 - 244 * v, GRAY, 13)
        label(x, 560, str(j), 17, INK, True, "middle")
        if j == 1:
            continue
        key = f"l{j}.b"
        line(x + 10, 531, x + 10, 531 - 244 * float(est[key]), SEA, 13)
        dot(x + 10, 531 - 244 * float(b[key]))
        err = 100 * (float(trial["predicted"][key]) - float(trial["measured"][key]))
        y = 312 + 37 * (j - 2)
        label(781, y + 5, str(j), 16, GRAY, True)
        line(945, y, 945 + err * 418, y, RED if err >= 0 else SEA, 11)
        label(
            1148,
            y + 6,
            fmt(err, 4) if abs(err) >= 0.00005 else fmt(err * 1e8, 2) + "×10⁻⁸",
            16,
            INK,
            False,
            "end",
        )
    line(945, 295, 945, 550, GRAY)
    line(746, 187, 746, 570)
    label(395, 589, "Угловой номер ℓ", 16, GRAY, False, "middle")
    label(947, 589, "Прогноз минус расчёт", 16, GRAY, False, "middle")
    line(48, 607, 1152, 607)
    label(
        48,
        641,
        "При ℓ = 1 есть только канал A. При ℓ = 4 прогноз и расчёт B дают "
        + fmt(b["l4.b"], 8)
        + ".",
        19,
        INK,
        True,
    )
    svg.append("</g></svg>")
    return "\n".join(svg) + "\n"


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    result = json.loads((folder / "ladder_check.json").read_text())
    write_file(folder / "comparison.svg", draw(result["observation"][0]))
