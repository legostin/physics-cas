"""Match vacuum energy and wall coupling. Keep continuous and lattice claims separate."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations

from . import dilation as d
from . import flux, lab
from . import flux_bounds as fb
from . import matching_bounds as mb
from . import matching_search as ms
from .barrier import SOURCE
from .casimir_shells import check
from .vacuum_series import Box

FORMAT = "physics-cas/matching/1"
MODEL = "2612.30255 (4.15), y=1, b=0, unwarped trace convention"
ENERGY = Q(1, 10**10)
GAUGE = Q(1, 10**15)


def parse(s):
    check(isinstance(s, dict) and s.get("mode") in ("continuous", "lattice"))
    fit = s["mode"] == "continuous"
    check(
        set(s) == {"mode", "energy"} | ({"ppm", "band"} if fit else {"x"}),
        "Проверьте поля matching",
    )
    check(type(s["energy"]) is int and abs(s["energy"]) <= 25, "Целевое значение вне окна")
    if fit:
        check(type(s["ppm"]) is int and abs(s["ppm"]) <= 100000 and type(s["band"]) is bool)
    else:
        check(
            type(s["x"]) is int and abs(s["x"]) <= ms.MAX_X and s["x"] % 2 == 1,
            "Нужен нечётный x в пределах поиска",
        )
    return fit


def numbers(strings, count):
    check(
        isinstance(strings, list)
        and len(strings) == count
        and all(
            isinstance(x, str) and 0 < len(x) <= 86 and all(k in "-0123456789/" for k in x)
            for x in strings
        ),
        "Проверьте точные координаты центра",
    )
    z = tuple(map(Q, strings))
    check(
        all(
            str(x) == str(q) and abs(q) <= 10**10 and q.denominator <= mb.PREC
            for x, q in zip(strings, z, strict=True)
        )
    )
    return z


def disjoint(a, b):
    return a.hi < b.lo or b.hi < a.lo


def ranges(s, ref):
    e = Q(s["energy"])
    de = ENERGY if s["band"] else Q(0)
    dg = GAUGE if s["band"] else Q(0)
    ratio = Box(1 - dg, 1 + dg).scale(Q(10**6 + s["ppm"], 10**6))
    return Box(e - de, e + de), ratio, ref * d.inverse(ratio)


def continuous(s, ref, submitted):
    e, g, v = ranges(s, ref)
    if submitted is None:
        points = [
            ms.proposal(p, s["energy"], s["ppm"]) for p in ms.intersections(s["energy"], s["ppm"])
        ]
    else:
        saved = submitted.get("solutions")
        check(isinstance(saved, list) and len(saved) <= 12)
        points = []
        for row in saved:
            check(isinstance(row, dict))
            vals = row.get("controls")
            check(
                isinstance(vals, list) and len(vals) == 3 and type(vals[1]) is int and vals[1] == 1
            )
            x, z = numbers([vals[0], vals[-1]], 2)
            points.append(((x, 1, z), numbers(row.get("center"), 10)))
    roots = []
    for t, c in points:
        check(1 <= abs(t[0]) <= ms.MAX_X and t[1] == 1 and t[-1] > 0)
        root = mb.isolate(t, c, v, e)
        k = 2 * round((t[0] - 1) / 2) + 1
        root["nearest_odd"] = k
        q = d.extract(root, "x")
        check(k - 1 < q.lo <= q.hi < k + 1)
        root["excludes_odd_x"] = not q.lo <= k <= q.hi
        roots.append(root)
    for a, b in combinations(roots, 2):
        check(disjoint(d.extract(a, "x"), d.extract(b, "x")), "Перекрываются интервалы потока")
    split = all(
        disjoint(d.extract(a, "planck_squared"), d.extract(b, "planck_squared"))
        for a, b in combinations(roots, 2)
    )
    return {
        "status": "multiple" if len(roots) > 1 else "single" if roots else "no_witness",
        "scope": "continuous relaxation only, lower count of isolated solutions",
        "target": {"energy": e.record(), "gauge_squared_ratio": g.record()},
        "solutions": roots,
        "distinct_masses": len(roots) > 1 and split,
    }


def lattice(s, ref, submitted):
    x, target = s["x"], s["energy"]
    if submitted is None:
        ts = ms.neighbours(x, target)
        centers = [ms.quantized(t, target) for t in ts]
    else:
        rows = submitted.get("sectors")
        check(isinstance(rows, list) and len(rows) == 2 and all(isinstance(r, dict) for r in rows))
        ts = []
        centers = []
        for row in rows:
            t = row.get("flux")
            check(
                isinstance(t, list)
                and len(t) == 3
                and all(type(v) is int for v in t)
                and t[:2] == [x, 1]
                and 0 < t[2] <= 10**9
            )
            ts.append(tuple(t))
            centers.append(numbers(row.get("center"), 10))
    r = []
    for t, c in zip(ts, centers, strict=True):
        fiber = (round(Q(-x, 12)), 0)
        row = fb.certify(t, c)
        row.update(raw=list(flux.lift(*t, *fiber)), fiber=list(fiber))
        row["observables"] = d.quantities(row)
        # Compute the ratio from volumes before rounding either coupling.
        wall = d.monomial(row, [1] * 6 + [0])
        v = (ref * d.inverse(wall) - mb.point(Q(1))).scale(10**6)
        row["gauge_ppm"] = fb.emit(v, 8)
        r.append(row)
    a, b = map(flux.energy, r)
    check(a.hi < target < b.lo and ts[1][2] - ts[0][2] == 8, "Целевой уровень не разделён соседями")
    return {
        "status": "bracketed",
        "scope": "two independent quantized wells at fixed x and y",
        "sectors": r,
        "gap": (b - a).record(),
    }


def compute(s, submitted=None):
    fit = parse(s)
    if submitted is None:
        zero = ms.ref_center()
    else:
        r = submitted.get("reference")
        check(isinstance(r, dict))
        zero = numbers(r.get("center"), 10)
    base, v = mb.reference(zero)
    result = (continuous if fit else lattice)(s, v, submitted)
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "source": SOURCE,
        "model": MODEL,
        "energy_unit": "10^-36 M4^4",
        "reference": deepcopy(base),
    } | result


def study(s):
    return compute(s)


def audit(z):
    check(isinstance(z, dict) and z.get("format") == FORMAT and "input" in z, "Неизвестный отчёт")
    r = compute(z["input"], z)
    check(lab.encode(r) == lab.encode(z), "Данные не подтверждены")
    return r


def replay(path):
    z = json.loads(path.read_text())
    audit(z)
    r = study(z["input"])
    check(lab.encode(r) == lab.encode(z), "Результаты поиска изменились")
    return r


def observe(z, extra):
    check(isinstance(extra, dict) and extra and "mode" not in extra)
    return study(audit(z)["input"] | extra)


def pretty(pair):
    return format(float(sum(map(Q, pair)) / 2), ".12g")


def summary(r):
    if "solutions" in r:
        print("Вещественные потоки. Число подтверждённых окрестностей", len(r["solutions"]))
        for row in r["solutions"]:
            print(
                "x ≈",
                pretty(row["x"]),
                "G ≈",
                pretty(row["G"]),
                "(M₄ ℓ₁₁)² ≈",
                pretty(row["planck_squared"]),
            )
        if r["distinct_masses"]:
            print("Интервалы масс Планка попарно не пересекаются")
        print("Поиск локальный. Квантование требует отдельной проверки.")
    else:
        for row in r["sectors"]:
            print(
                "x, y, G",
                *row["flux"],
                "энергия ≈",
                pretty(row["energy"]),
                "изменение g₄² в ppm ≈",
                pretty(row["gauge_ppm"]),
            )
        print("Два разрешённых сектора. Единица энергии 10⁻³⁶ M₄⁴.")


def main(argv):
    from . import matching_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "matching",
        "Искать разные минимумы при общих заданных величинах",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=matching_lean,
    )
