"""Compare minimal translation groups and the first unconstrained mass matrices."""

from fractions import Fraction as Q


def figure(results, checks):
    ink, sub, rule, teal, rust = "#172f43", "#506476", "#d6dfe3", "#006d69", "#a64324"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 750" width="1200" height="750" role="img" aria-labelledby="title desc">',
        '<title id="title">Сколько копий нужно и что меняет их расположение</title>',
        '<desc id="desc">Для двух независимых углов сокращение степеней с первой по третью требует хотя бы восьми копий. Из трёх минимальных групп одну отвергает проверка кривизны, если масса даётся первым оставшимся членом.</desc>',
        '<rect width="1200" height="750" fill="#fcfcfa"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def text(x, y, label, size=17, col=ink, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" font-weight="{weight}" text-anchor="{anchor}">{label}</text>'
        )

    def line(x, y, a, b, col=rule, w=1):
        svg.append(f'<path d="M{x} {y}L{a} {b}" stroke="{col}" stroke-width="{w}"/>')

    def dot(x, y, r, c):
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}" stroke="#fcfcfa" stroke-width="1.5"/>'
        )

    text(45, 50, "Что меняет симметрия скрытых копий?", 32, ink, 700)
    text(
        46,
        88,
        "Два исходных поля   ·   Один видимый сектор и его копии   ·   Равные вклады в вакуумную энергию",
        18,
        sub,
    )
    text(45, 143, "Минимальное число секторов", 21, ink, 700)
    text(45, 174, "Сумма одинакова при любом значении полей", 16, sub)
    text(45, 198, "для полиномов до указанной степени.", 16, sub)
    for j in range(0, 61, 10):
        y = 584 - 5.4 * j
        line(74, y, 523, y)
        text(64, y + 5, j, 14, sub, 400, "end")
    for i, v in enumerate(checks["frontier"]):
        x = 100 + 44 * i
        y = 584 - 5.4 * v["copies"]
        color = teal if i == 2 else "#48687f"
        line(x, 584, x, y, color, 19)
        text(x, y - 10, v["copies"], 17, color, 700, "middle")
        text(x, 612, v["order"], 16, color, 700 if i == 2 else 400, "middle")
    text(298, 652, "Степень полинома", 17, ink, 500, "middle")
    line(553, 132, 553, 665)
    text(589, 143, "Три варианта для восьми секторов", 21, ink, 700)
    text(589, 174, "Фазы в долях оборота. Оранжевый указывает", 16, sub)
    text(589, 198, "на видимый сектор в начале координат.", 16, sub)
    for i, k in enumerate(("eight", "skew", "reverse")):
        c = results[k]
        x = 612 + i * 189
        y = 399
        for j in range(9):
            shade = rule if 0 < j < 8 else "#92a5af"
            line(x + 17 * j, y - 136, x + 17 * j, y, shade)
            line(x, y - 17 * j, x + 136, y - 17 * j, shade)
        for u, v, w in c["test"]["nodes"]:
            dot(x + float(Q(u)) * 136, y - float(Q(v)) * 136, 6.5, rust if u == v == "0" else teal)
        text(x + 68, 241, "Группа " + str(i + 1), 17, ink, 650, "middle")
        label = "Исключена" if c["clock"]["status"] == "refuted" else "Вопрос открыт"
        text(x + 68, 436, label, 16, rust if i == 0 else teal, 700, "middle")
        text(x + 68, 462, "Оси заданы" if i == 0 else "Оси свободны", 15, sub, 400, "middle")
    line(589, 492, 1146, 492)
    text(589, 530, "Если массу задаёт только четвёртая степень", 19, ink, 700)
    text(589, 566, "У первой группы максимальная кривизна сигнала", 17, sub)
    text(589, 593, "в 16 раз меньше, чем требуют три окна E3/Sr.", 17, sub)
    text(589, 633, "Для двух других групп данный тест оставляет", 17, sub)
    text(589, 660, "возможность согласия с часами.", 17, sub)
    line(45, 691, 1150, 691)
    text(
        45,
        725,
        "Локальная доля энергии до 1 %   ·   Гармоническое движение   ·   Условная проверка без обнаружения полей",
        16,
        sub,
    )
    return "\n".join(svg + ["</g></svg>", ""])
