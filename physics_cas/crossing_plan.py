"""Apply the exact two-wave sampling theorem to a finite schedule."""

from . import jet_schedule
from .copy_algebra import check

SCOPE = (
    "Exact, known constant background. Positive polynomial degree caps. At each "
    "site all derivative orders from zero through order are measured. The criterion "
    "decides the shared-scalar pair for every input in a differential field admitting "
    "square roots. This is a worst-case statement, not an individual fit."
)


def run(data):
    from .crossing import FORMAT

    check(type(data) is dict and data.keys() == {"mode", "degrees", "probes"})
    check(data["mode"] == "schedule")
    caps = data["degrees"]
    check(type(caps) is list and len(caps) == 2, "Для degrees нужны две границы")
    probes = data["probes"]
    check(type(probes) is list and probes)
    for p in probes:
        check(
            type(p) is dict and p.keys() <= {"u", "v", "order"} and ("u" in p or "v" in p),
            "Каждый замер должен задавать u и/или v",
        )
    axes = {
        axis: jet_schedule.plan([(p[axis], p.get("order", 0)) for p in probes if axis in p], deg)
        for axis, deg in zip(("u", "v"), caps, strict=True)
    }
    counterexamples = []
    for axis, row in axes.items():
        if row["missing"]:
            counterexamples.append(
                {
                    "unresolved": axis,
                    "other_profile": "1-v" if axis == "u" else "1-u",
                    "middle": [0, 4, 0],
                    "common_profile": "4",
                    "changed_profile": "4 + normalized blind term",
                    "shared_square_counts": [2, 3],
                    "distinguishing_site": row["additional"]["site"],
                    "values": [4, 5],
                }
            )
    return {
        "input": data,
        "format": FORMAT,
        "scope": SCOPE,
        "axes": axes,
        "counterexamples": counterexamples,
        "status": "insufficient" if counterexamples else "determining",
    }


def summary(row):
    print(
        "Расписание различает все случаи."
        if row["status"] == "determining"
        else "Два и три поля могут давать одинаковые результаты по всему расписанию."
    )
    for axis, r in row["axes"].items():
        print(f"{axis} · независимых условий {r['capacity']}, требуется {r['degree'] + 1}")
        more = r["additional"]
        if more:
            print(
                f"При {axis} = {more['site']} предсказания двух примеров равны 4 и 5."
                f" Для гарантии измерьте здесь значение и производные до порядка {more['order']}."
                if more["order"]
                else f"Для гарантии добавьте значение при {axis} = {more['site']}. "
                "Предсказания двух примеров равны 4 и 5."
            )
