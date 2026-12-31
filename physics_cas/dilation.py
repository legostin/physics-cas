"""Search for scale tests and compare gauge and gravity in one minimum."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from . import dilation_search as powers
from . import flux, lab
from . import flux_bounds as bounds
from .barrier import SOURCE
from .box_jet import pi
from .casimir_shells import check
from .vacuum_series import Box

FORMAT = "physics-cas/dilation/1"
TWO_PI = (2 * pi()).box()


def inverse(a):
    check(a.lo > 0)
    return Box(1 / a.hi, 1 / a.lo)


def extract(row, name):
    return Box(*map(Q, row[name]))


def monomial(row, exponents):
    """Outward estimate at the unknown critical point. All entries are positive."""
    x = list(map(Q, row["center"][:7]))
    err = Q(row["proof"]["position_error"])
    center = prod(a**b for a, b in zip(x, exponents, strict=True))
    # In the logarithmic chart of flux_bounds the weights are linear.
    slope = [powers.dot(exponents, bounds.logs([int(i == j) for i in range(7)])) for j in range(7)]
    u = sum(map(abs, slope)) * err
    check(0 <= u < 1)
    return Box(center * (1 - u), center / (1 - u))


def quantities(row):
    """Action normalization of an unbroken, constant generator. No thresholds."""
    p = TWO_PI
    g2 = (p.power(7) * monomial(row, [-1] * 6 + [0])).scale(8)
    mass2 = (monomial(row, [1] * 7) * inverse(p.power(8))).scale(Q(1, 8))
    ratio = (monomial(row, [-1, -1, 1, 1, 2, 0, 1]) * inverse(p.power(3))).scale(Q(1, 2))
    z = monomial(row, [0] * 6 + [1])
    combo = monomial(row, [0, 0, 2, 2, 3, 1, 1])
    norm = (g2 * combo * inverse(p.power(10))).scale(Q(1, 16))
    ell = (p.power(3) * monomial(row, [0, 0, -1, -1, -1, 0, -1])).scale(8)
    e = (flux.energy(row) * mass2 * inverse(ell.power(2))).scale(Q(1, 10**36))
    # Curvature of the log test path, in units of ell² at the point.
    curvature = ratio.power(2).scale(2) - ratio.scale(Q(3, 2)) - e.scale(143)
    for a, b in ((norm, ratio), (g2 * mass2, z * inverse(p))):
        check(max(a.lo, b.lo) <= min(a.hi, b.hi))
    check(Q(1, 15) < ratio.lo <= ratio.hi < 1 and curvature.lo > 0)
    if e.lo >= 0:
        check(ratio.lo > Q(3, 4))
    return {
        "gauge_squared": bounds.emit(g2, 29),
        "planck_squared": bounds.emit(mass2, 3),
        "Z": bounds.emit(z, 14),
        "ratio": bounds.emit(ratio, 17),
        "curvature": bounds.emit(curvature, 16),
    }


@lru_cache(maxsize=96)
def locate(t, seed):
    """The seed chooses a basin. Only the rational enclosures decide acceptance."""
    from functools import partial

    from . import barrier_model as m
    from .stationary import Family

    y = m.coordinates(seed, [0, 0, 0])
    model = Family(partial(m.pieces, flux=t, order=64), m.VOLUME)
    lengths, shifts = m.physical(model.at(y, [0.0, 0.0], 0).y)
    grid = (3, 5, 7, 7, 6, 7, 7, 14, 14, 13)
    initial = tuple(
        Q(round(float(u) * 10**d), 10**d) for u, d in zip((*lengths, *shifts), grid, strict=True)
    )
    return bounds.refine(t, initial)


def minimum(s, submitted=None):
    check(set(s) == {"mode", "raw", "seed"})
    flux.parameters({"mode": "project", "raw": s["raw"]})
    check(
        isinstance(s["seed"], list)
        and len(s["seed"]) == 7
        and all(type(x) is int and 0 < x < 10**10 for x in s["seed"]),
        "Укажите семь округлённых длин для поиска",
    )
    info = flux.coordinates(s["raw"])
    t = tuple(info["flux"])
    check(t[-1] > 0 and t[1] != 0, "Для локального поиска здесь нужны G > 0 и y ≠ 0")
    if submitted is None:
        center = locate(t, tuple(s["seed"]))
        row = bounds.certify(t, center)
    else:
        check(isinstance(submitted, dict))
        row = flux.at(t, {t: submitted.get("center")})
    row.update(raw=info["raw"], fiber=info["fiber"])
    return {
        "status": "minimum",
        "source": SOURCE,
        "scope": "2612.30255 (4.15), unwarped action, fixed trace, b=0",
        "units": "10^-36 M4^4, lengths in l11",
        "row": row,
        "observables": quantities(row),
    }


def compute(s, report=None):
    check(isinstance(s, dict) and s.get("mode") in ("search", "minimum"), "Неизвестный режим")
    if s["mode"] == "search":
        result = powers.search(s)
    else:
        result = minimum(s, None if report is None else report.get("row", {}))
    return {"format": FORMAT, "input": deepcopy(s)} | result


def study(s):
    return compute(s)


def audit(z):
    check(isinstance(z, dict) and z.get("format") == FORMAT and "input" in z, "Неизвестный отчёт")
    if z["input"] and isinstance(z["input"], dict) and z["input"].get("mode") == "minimum":
        check(isinstance(z.get("row"), dict))
    result = compute(z["input"], z)
    check(lab.encode(result) == lab.encode(z), "Данные не подтверждены")
    return result


def replay(path):
    z = json.loads(path.read_text())
    audit(z)
    result = study(z["input"])
    check(lab.encode(result) == lab.encode(z), "Поиск выбрал другой центр")
    return result


def observe(z, extra):
    check(isinstance(extra, dict) and extra and "mode" not in extra)
    return study(audit(z)["input"] | extra)


def summary(r):
    if r["status"] == "minimum":
        row = r["row"]
        print("Квантованные потоки x, y, G", *row["flux"])
        print("Энергия × 10⁻³⁶ M₄⁴", *row["energy"])
        for k, title in (
            ("gauge_squared", "g₄²"),
            ("planck_squared", "(M₄ ℓ₁₁)²"),
            ("ratio", "a/ℓ_B"),
            ("curvature", "Кривизна вдоль найденной линии в единицах ℓ_B²"),
        ):
            b = extract(r["observables"], k)
            print(title, "≈", format(float((b.lo + b.hi) / 2), ".12g"))
        print("Ведущий потенциал. Нормировка действия без пороговых поправок.")
        return
    print("Бинарных систем", r["candidates"], "подходящих прямых", len(r["lines"]))
    for line in r["lines"]:
        print("Направление", *line["direction"], "устраняет степени", *line["roots"])
        if line["ratio_floor"]:
            print("В неотрицательном минимуме K/A ≥", line["ratio_floor"], "при A > 0")
        if r["input"]["probes"]:
            print("Множители пробных поправок", *line["residues"][-len(r["input"]["probes"]) :])
    if r["status"] == "unresolved":
        print("Положительная нижняя граница этим способом не получена")


def main(argv):
    from . import dilation_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "dilation",
        "Искать изменения масштаба и границы калибровочной связи",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=dilation_lean,
    )
