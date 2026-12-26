"""Minimum catalogue size for an exact cancellation, and the change of ranking."""

from fractions import Fraction as Q


def figure(results, extra):
    primary = results["survey"]
    hits = extra["first_at_fixed_matching"]
    body = [
        k
        for k in ("Be", "Al", "Rh", "V", "Ti", "Pt", "TA6V", "PtRh")
        if k in primary["input"]["bodies"]
    ]
    data = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1090" height="596" viewBox="0 0 1090 596" role="img" aria-labelledby="title desc">',
        '<title id="title">Когда исчезает разность ускорений?</title>',
        '<desc id="desc">Размер самой малой геометрии с компенсацией на фиксированном срезе и минимальное отношение амплитуд для двух библиотек.</desc>',
        '<rect width="1090" height="596" fill="#f8f9f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]
    ink, grey, teal, orange = "#122e43", "#476371", "#097965", "#c55832"
    colors = {2: "#f5d8cb", 3: "#f2c6b1", 4: "#edab87", 5: "#e68f66", 6: "#db7859"}

    def text(x, y, msg, size=16, color=ink, weight=400, anchor="start"):
        data.append(
            f'<text x="{x}" y="{y}" font-weight="{weight}" font-size="{size}" fill="{color}" text-anchor="{anchor}">{msg}</text>'
        )

    def rect(x, y, w, h, color, r=2):
        data.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{color}"/>')

    text(30, 34, "070    /    ОТКЛИК НА КОЛЕБАНИЯ ОБЩЕГО ПОЛЯ", 15, teal, 700)
    text(30, 78, "Какие материалы различают модели?", 31, ink, 700)
    text(30, 131, "Первая точная компенсация", 21, ink, 700)
    text(30, 158, "Минимальное число пар радиусов при 5 ≤ K ≤ 7", 16, grey)
    text(30, 180, "Для таблицы взяты базовые ядерные и слабые коэффициенты", 14, grey)
    for i, a in enumerate(body[:-1]):
        y = 226 + 42 * i
        text(88, y + 6, a, 15, ink, 700, "end")
        for j in range(i + 1, len(body)):
            b = body[j]
            x = 76 + 57 * j
            if not i:
                text(x, 207, b, 14, ink, 600, "middle")
            n = hits.get(a + "_" + b, {}).get("size")
            rect(x - 27, y - 15, 54, 38, colors[n] if n else teal)
            text(x, y + 11, n or "—", 19, ink if n else "#fff", 700, "middle")
    text(30, 541, "V–Ti сохраняет контраст во всём диапазоне", 16, teal, 700)
    text(30, 565, "до шести пар. Отклик источника проверяется отдельно.", 15, grey)
    rect(530, 113, 1, 450, "#c9d3d3")
    text(563, 131, "Гарантированное отношение", 21, ink, 700)
    text(563, 158, "Модуль среднего η для Земли на единицу амплитуды", 16, grey)
    text(563, 180, "δα/α. Здесь варьируются все три коэффициента.", 16, grey)
    for j, (k, color) in enumerate([("survey", teal), ("four", orange)]):
        rect(563 + 210 * j, 207, 15, 12, color)
        text(586 + 210 * j, 218, f"До {3 + j} пар радиусов", 15, grey)
    for i, key in enumerate(("Be_Rh", "Be_V", "Be_Ti", "Be_Al", "TA6V_PtRh")):
        y = 255 + 54 * i
        text(666, y + 11, key.replace("_", "–"), 15, ink, 700, "end")
        for j, (kind, color) in enumerate([("survey", teal), ("four", orange)]):
            ratio = Q(results[kind]["pairs"][key]["lower"])
            w = round(39200 * float(ratio), 2)
            rect(679, y - 7 + 19 * j, max(1, w), 12, color)
            value = f"{float(ratio):.6f}".replace(".", ",") if ratio else "0"
            text(687 + w, y + 5 + 19 * j, value, 15, color, 600)
    text(563, 541, "При добавлении четвёртой пары меняется лидер.", 16, ink, 700)
    text(563, 565, "Ранжирование предполагает равную точность измерений.", 15, grey)
    return "\n".join([*data, "</g>", "</svg>", ""])
