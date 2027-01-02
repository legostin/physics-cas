"""Show the difference between a broad certificate and narrowing enclosures."""

from fractions import Fraction as Q

from .edges_numerics import enclose


def figure(results, metadata):
    ink = "#122f47"
    gray = "#506575"
    teal = "#037364"
    blue = "#1756a2"
    red = "#ae4222"
    pale = "#e4ecf1"
    svg = [
        f"""<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="792" viewBox="0 0 1100 792" role="img" aria-labelledby="title desc">
<title id="title">Первый целый масштаб и оценка вещественного порога</title>
<desc id="desc">В данном семействе профилей масштабы один и два невозможны. Все целые масштабы от трёх допускают решение. Зелёный отрезок показывает, где может лежать граница для единичной амплитуды по данным интервального интегрирования.</desc>
<rect width="1100" height="792" fill="white"/>
<g fill="{ink}" font-family="Arial,Helvetica,sans-serif">"""
    ]

    def text(x, y, t, size=17, c=ink, w=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-weight="{w}" font-size="{size}" text-anchor="{anchor}" fill="{c}">{t}</text>'
        )

    def mid(x, y, t, size=17, c=ink, w=400):
        text(x, y, t, size, c, w, "middle")

    def line(x1, y1, x2, y2, color=pale, width=1):
        svg.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{color}" stroke-width="{width}"/>')

    def bar(left, right, y, c, w=15):
        line(left, y, right, y, c, w)
        for v in (left, right):
            line(v, y - w / 2 - 4, v, y + w / 2 + 4, c, 2)

    text(40, 46, "Порог согласования двух волн", 34, ink, 700)
    text(
        41,
        81,
        "При любом 0 &lt; ε ≤ 1 первый подходящий целый масштаб n равен 3. Это доказано в Lean.",
        19,
        gray,
    )
    line(103, 143, 1015, 143, gray, 2)
    for i in range(1, 10):
        x = 103 + 111 * (i - 1)
        c = teal if i >= 3 else red
        svg.append(f'<circle cx="{x}" cy="143" r="23" fill="{c}"/>')
        mid(x, 150, str(i), 21, "white", 700)
    mid(158, 201, "Исключены", 19, red, 700)
    mid(663, 201, "Есть гладкие решения при всех целых n от 3", 19, teal, 700)
    line(40, 229, 1060, 229)
    text(40, 269, "Уточнение порога между 2 и 3", 25, ink, 700)
    text(
        41,
        302,
        "При ε = 1 считаем интегралы с округлением наружу. Каждая полоса показывает весь допустимый интервал.",
        17,
        gray,
    )
    text(41, 346, "Ячеек", 16, gray, 600)

    def axis(x):
        return 196 + 840 * (float(x) - 2.268) / 0.0045

    for x in ("2.268", "2.269", "2.270", "2.271", "2.272"):
        c = red if x == "2.270" else teal if x == "2.271" else gray
        mid(axis(x), 346, x.replace(".", ","), 16, c, 600)
        line(axis(x), 362, axis(x), 544, c if c != gray else pale, 1.5)
    for i, bits in enumerate((13, 14, 16, 18)):
        row = 382 + i * 46
        _, ((p, P), (q, S), (r, R)) = enclose(Q(1), bits)
        l, h = 2 + 2 * (p - S) / R, 2 + 2 * (P - q) / r
        c = blue if i < 3 else teal
        text(42, row + 6, f"{2**bits:,}".replace(",", " "), 18, c, 600)
        bar(axis(l), axis(h), row, c)
    text(42, 582, "2,270 ниже порога", 18, red, 700)
    text(1045, 582, "2,271 выше порога", 18, teal, 700, "end")
    mid(642, 582, "2,27027 &lt; n* &lt; 2,27038", 18, ink, 700)
    line(40, 610, 1060, 610)
    text(40, 651, "Что изменилось в оценке", 23, ink, 700)
    text(
        41,
        688,
        "При ε = 1 прежнее достаточное условие начиналось с n = 37. Интегральные оценки дали n = 3.",
        18,
    )
    text(
        41,
        718,
        "Интервалы вычислены на Python. Lean проверяет выводы о вещественном пороге при условии,",
        18,
    )
    text(
        41,
        748,
        "что три входных величины лежат в указанных интервалах. Целочисленный результат от них не зависит.",
        18,
    )
    svg.append("</g></svg>\n")
    return "\n".join(svg)
