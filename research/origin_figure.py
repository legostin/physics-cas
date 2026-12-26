"""A plot of the two different experiments in 069, using the generated reports."""

from fractions import Fraction as Q


def figure(results, checks):
    rows = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="624" viewBox="0 0 1060 624" role="img" aria-labelledby="title desc">',
        '<title id="title">Один геометрический скаляр и три калибровочных сектора</title>',
        '<desc id="desc">Вверху отбор по измерениям. Внизу меняется расчёт ядерного масштаба при одном и том же синтетическом сигнале часов.</desc>',
        '<rect width="1060" height="624" fill="#f6f7f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]
    muted, ink, green, red = "#476371", "#112d3e", "#087261", "#b13f2e"

    def label(x, y, msg, size=18, color=ink, bold=False, anchor="start"):
        rows.append(
            f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" text-anchor="{anchor}" font-weight="{700 if bold else 400}">{msg}</text>'
        )

    def line(x1, y1, x2, y2, c, h=1):
        rows.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{c}" stroke-width="{h}"/>')

    unit = results["unit"]
    bare = results["bare"]["after"]
    label(38, 41, "01    ПОЛНАЯ СВЯЗЬ     /     ОПУБЛИКОВАННЫЕ ИЗМЕРЕНИЯ", 16, green, True)
    label(38, 78, "Какие геометрии проходят проверки?", 29, ink, True)
    cards = [
        (unit["count"], "профилей", "до проверок"),
        (unit["initial"]["retained"], "после опытов", "со свободным падением"),
        (bare["retained"], "после проверки", "радиосигнала и часов"),
        (bare["families"]["linked"]["retained"], "со связью объёма", "и всех трёх секторов"),
    ]
    for j, (n, a, b) in enumerate(cards):
        x = [38, 250, 530, 807][j]
        label(x, 142, str(n), 46, red if j == 3 else ink, True)
        label(x, 171, a, 17, muted)
        label(x, 194, b, 17, muted)
        if j:
            line(x - 29, 108, x - 29, 196, "#cbd4d6")
    line(38, 224, 1022, 224, "#b5c3c8")
    label(38, 261, "02    ОСЛАБЛЕННАЯ СВЯЗЬ     /     СИНТЕТИЧЕСКАЯ ПРОБА", 16, green, True)
    label(38, 299, "Сколько профилей допускают один сигнал часов?", 28, ink, True)
    label(38, 335, "Прогноз по свободному падению для трёх значений K  ·  шкала в 10⁻¹²", 18, muted)

    def px(value):
        return round(755 + float(Q(value)) * 34, 2)

    for x in range(-16, 5, 4):
        line(px(x), 364, px(x), 521, "#d1dcde")
        label(px(x), 548, str(x).replace("-", "−"), 16, muted, anchor="middle")
    for j, r in enumerate(sorted(checks["sensitivity"][:3], key=lambda item: item["K"])):
        y = 389 + 57 * j
        label(38, y + 6, "K = " + str(r["K"]), 19, ink, True)
        lo, hi = [px(r["clock"][i]["end"]) for i in (0, -1)]
        line(lo, y, hi, y, green, 10)
        label(1018, y + 6, "Осталось  " + str(len(r["compatible"])), 17, ink, True, anchor="end")
    lo, hi = map(px, results["recover"]["simulation"]["synthetic"])
    rows.append(
        f'<rect x="{lo}" y="357" width="{hi - lo:.2f}" height="168" fill="{red}" opacity="0.8"/>'
    )
    line(38, 589, 65, 589, red, 9)
    label(78, 595, "Пробная полоса", 18, ink)
    line(302, 589, 332, 589, green, 9)
    label(345, 595, "Допустимый отклик α", 18, ink)
    label(1021, 595, "K задаёт отклик масштаба КХД", 17, muted, anchor="end")
    return "\n".join([*rows, "</g>", "</svg>", ""])
