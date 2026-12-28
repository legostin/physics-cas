"""Show the ambiguity and the separate role of the energy test."""

from fractions import Fraction as Q


def figure(z):
    cases = z["cases"]
    ink, grey, teal, red, line = "#17354b", "#496072", "#006f66", "#aa4227", "#c6d5db"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="720" viewBox="0 0 1200 720" role="img" aria-labelledby="t d">',
        '<title id="t">Знак связи и положение полей</title>',
        '<desc id="d">В каждом столбце обе траектории проходят проверку часов и дают противоположные знаки в свободном падении. В другой серии при 6,4 ГэВ семейству около седла не хватает допустимой энергии.</desc>',
        '<rect width="1200" height="720" fill="#fbfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, s, size=17, c=ink, b=400, a="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" font-weight="{b}" text-anchor="{a}">{s}</text>'
        )

    def path(d, color=line, w=1):
        svg.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{w}"/>')

    def rect(x, y, w, h, c):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{c}" rx="5"/>')

    text(45, 52, "Часы согласуются с обоими знаками свободного падения", 30, ink, 700)
    text(
        45,
        86,
        "Прогноз для одних и тех же трёх окон при H = 20 ГэВ. В каждой колонке один потенциал и одна связь.",
        18,
        grey,
    )
    text(46, 147, "Положение полей", 18, grey)
    for i, label in enumerate(("Вблизи минимума", "Вблизи седла")):
        text(46, 215 + 88 * i, label, 20, ink, 600)
    for i, (k, title) in enumerate((("highMinus", "D = −5"), ("highPlus", "D = +5"))):
        x = 332 + 415 * i
        text(x + 202, 147, title, 22, ink, 700, "middle")
        w = cases[k]["witness"]
        value = int(Q(w["minimum"]) * 100000)
        for j, sign in enumerate(w["signs"]):
            y = 169 + 88 * j
            rect(x, y, 402, 78, "#dcefec" if sign > 0 else "#f9e8e0")
            op = "≥ +0," if sign > 0 else "≤ −0,"
            text(
                x + 201,
                y + 48,
                f"10¹⁸ C(η) {op}{value:05d}",
                23,
                teal if sign > 0 else red,
                700,
                "middle",
            )
    text(
        46,
        374,
        "Все четыре семейства проходят 102 окна E3/Sr. Синхронных данных по свободному падению здесь нет.",
        17,
        grey,
    )
    path("M45 400H1155")
    text(46, 445, "Хватит ли энергии для движения вблизи седла?", 24, ink, 700)
    text(
        46,
        477,
        "Отдельная проверка при D = −5 и начальной скорости медленной моды от 97 до 97,2% опорной.",
        17,
        grey,
    )

    def pos(t):
        return round(675 + (t - 100) * 790)

    rect(pos(Q("99.4")), 499, 675 - pos(Q("99.4")), 119, "#e9f4f0")
    for i in range(-3, 4):
        x = pos(100 + Q(i, 5))
        path(f"M{x} 499V618", grey if not i else line, 2 if not i else 1)
        text(x, 643, (f"{100 + i / 5:.1f}%").replace(".", ","), 16, grey, 400, "middle")
    for i, (k, h, c) in enumerate((("lower", "6,4 ГэВ", red), ("upper", "6,5 ГэВ", teal))):
        l, u = [100 * Q(v) for v in cases[k]["trials"]["s01"]["energy_in_budgets"]]
        y = 527 + 59 * i
        text(46, y + 6, h, 19, ink, 700)
        x1, x2 = pos(l), pos(u)
        path(f"M{x1} {y}H{x2}", c, 8)
        for x in (x1, x2):
            path(f"M{x} {y - 10}v20", c, 3)
        note = "выше лимита" if not i else "в пределах лимита"
        text(x1 - 14, y + 6, note, 17, c, 600, "end")
    text(
        46,
        695,
        "За 100% принят бюджет в 1% опорной плотности. Отрезки показывают строгие оценки для двух семейств.",
        17,
        grey,
    )
    return "\n".join(svg + ["</g></svg>"]) + "\n"
