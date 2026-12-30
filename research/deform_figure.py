"""A pair of hidden velocity multisets and the inverse problems that expose them."""

from math import log10


def figure(results, audit):
    ink, grey, teal, red, line = "#15324a", "#475f73", "#006d63", "#ad3c23", "#cdd8df"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Как энергия различает деформации тора</title>',
        '<desc id="d">Из 33 649 вариантов пятимерной задачи остаются два, пока не добавлен коэффициент пятого порядка. Для шести радиусов последнее различие появляется в шестом порядке.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{s}</text>'
        )

    def path(d, c=line, w=1, style=""):
        svg.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" {style}/>')

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    def label(n):
        return f"{n:,}".replace(",", " ")

    def dot(x, y, c, r=6):
        svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')

    text(52, 43, "PHYSICS CAS     /     ИССЛЕДОВАНИЕ 103", 15, teal, 700)
    text(52, 94, "Как энергия различает деформации тора", 36, ink, 700)
    text(
        52,
        134,
        "Синтетический тест с пятью и шестью радиусами. Ищем скорости изменения их логарифмов.",
        19,
        grey,
    )
    path("M52 161H1148")
    text(52, 206, "Два набора после четвёртого порядка", 22, ink, 700)
    text(52, 238, "Числа над точками — числители при знаменателе 9", 16, grey)
    x0, dx = 100, 24
    for i in range(-9, 10):
        x = x0 + (i + 9) * dx
        path(f"M{x} 279V394", line, 1.8 if i % 3 == 0 else 0.7)
        if i % 3 == 0:
            text(
                x,
                421,
                {-9: "−1", -6: "−⅔", -3: "−⅓", 0: "0", 3: "⅓", 6: "⅔", 9: "1"}[i],
                16,
                grey,
                400,
                "middle",
            )
    for j, c in enumerate((teal, red)):
        y = 301 + j * 70
        text(57, y + 6, "AB"[j], 18, c, 700)
        path(f"M100 {y}H532", line, 1.5)
        for i in results["order4"]["sample"][j]["values"]:
            x = x0 + (i + 9) * dx
            dot(x, y, c, 8)
            text(x, y - 15, str(i).replace("-", "−"), 14, c, 700, "middle")
    text(52, 466, "Пятый коэффициент отношения энергий", 18, ink, 700)
    value = float(audit["ratios"]["measure5"][-1])
    for j, c in enumerate((teal, red)):
        y = 510 + j * 39
        text(57, y + 5, "AB"[j], 17, c, 700)
        path(f"M100 {y}H532", line)
        pos = 316 + (-1) ** j * value * 8.5
        rect(min(316, pos), y - 8, abs(316 - pos), 16, c)
        tag = f"{value:.3f}".replace(".", ",")
        text(
            540 if not j else 91,
            y + 6,
            ("+" if not j else "−") + tag,
            16,
            c,
            700,
            "end" if not j else "start",
        )
    path("M316 490V569", grey, 1.5)
    text(316, 591, "0", 15, grey, 400, "middle")
    path("M586 187V596")
    text(622, 206, "Сколько кандидатов осталось", 22, ink, 700)
    text(622, 238, "Логарифмическая шкала", 17, grey)
    for j, c in enumerate((teal, ink)):
        x = 888 + 132 * j
        path(f"M{x} 233h25", c, 3, 'stroke-dasharray="5 3"' if j else "")
        text(x + 31, 238, f"{5 + j} радиусов", 15, c, 700)
    for i in range(6):
        y = 531 - i * 48
        path(f"M711 {y}H1138", line, 0.9)
        text(699, y + 5, label(10**i), 14, grey, 400, "end")
    for k in range(7):
        x = 728 + 65 * k
        text(x, 568, str(k), 16, grey, 400, "middle")
    text(916, 593, "До какого порядка известна энергия", 16, grey, 400, "middle")
    for j, (key, c) in enumerate((("order5", teal), ("order6", ink))):
        data = results[key]
        ns = [data["total"]] + [a["remaining"] for a in data["history"]]
        pts = [(728 + 65 * k, round(531 - 48 * log10(q), 2)) for k, q in enumerate(ns)]
        path(
            "M" + "L".join(f"{x} {y}" for x, y in pts),
            c,
            2.8,
            'stroke-dasharray="5 3"' if j else "",
        )
        for k, ((x, y), v) in enumerate(zip(pts, ns, strict=True)):
            if j == 1 and k in (3, 4):
                continue
            dot(x, y, c, 5)
            if j == 0 and k in (3, 4):
                dot(x, y, ink, 2.5)
            if j == 0 and k in (3, 4):
                continue
            dx = (
                (-8 if k == 0 else -13)
                if j == 0 and k <= 1
                else 18
                if j == 1 and k in (1, 2)
                else 0
            )
            text(x + dx, y + 19 if j == 0 else y - 12, label(v), 14, c, 700, "middle")
    text(923, 500, "2", 15, ink, 700, "middle")
    text(988, 500, "2", 15, ink, 700, "middle")
    path("M52 619H1148")
    text(52, 657, "Как влияет точность расчёта для пяти радиусов", 18, ink, 700)
    text(
        52,
        690,
        "С 64 слоями решётки остаётся один кандидат, но оценка остатка слишком велика. С 192 слоями он подтверждён.",
        16,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
