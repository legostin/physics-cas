"""Nonlinear exclusion tests using finite clock windows and a Casimir spectrum."""

import json
from collections import Counter
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil

from . import lab, radiative, shield, vacuum
from .casimir_shells import check
from .evolve_model import coupling
from .exposure_gravity import background, coefficients, gravity, instability
from .exposure_pair import compare, pair_bounds
from .exposure_regimes import Clock, assess
from .exposure_spectrum import compile_spectrum, estimates, matter
from .levels_models import number
from .mixing_bounds import Turn, rows
from .mixing_cover import TAU_HI
from .shield_fourier import Group

FORMAT = "physics-cas/exposure/1"


@lru_cache(maxsize=16)
def parent(text):
    return radiative.study(json.loads(text))


def setup(spec):
    required = {
        "source",
        "scale",
        "gravity",
        "response",
        "mass_ev",
        "matter_ev",
        "kernel",
        "scope",
        "cut",
        "stop",
    }
    check(isinstance(spec, dict) and required <= spec.keys() <= required | {"step_ev", "pick"})
    source = spec["source"]
    r = parent(lab.encode(source))
    torus = source["source"]
    check("source" in torus, "Нужна исходная модель часов")
    group = Group.parse(torus["scheme"])
    vc = vacuum.study(torus["source"])
    f = vacuum.first(group)
    check(f >= 4)
    cap = max(abs(Q(t)) for t in vc["coupling"])
    check(
        vacuum.symmetry(group, radiative.interval(vc["coupling"]), None)["positive_fourier"],
        "Вклад вещества должен иметь неотрицательные коэффициенты при 1−cos",
    )
    src = torus["source"]["source"]
    check("probe" in src)
    profile = shield.study(src)["response"]["profile"]
    check(profile["clock"] == ["-1", "-1"])
    probe = src["probe"]
    table = tuple(rows(probe["data"]))
    turn = Turn.load(table, probe["turn"])
    G, R, M, H = (number(spec[k]) for k in ("gravity", "response", "mass_ev", "matter_ev"))
    check(G > 0 and R > 0 and 1 <= M <= 10**20 and 0 <= H <= 10**20)
    rho = Q("0.4e15") * Q("1.602176634e-19")
    gain = 4 * TAU_HI * G * rho * 86400**2 * 10**18 * R / 299792458**2
    check(gain == number(probe["gain"]), "Проверьте единицы и бюджет энергии")
    scale = radiative.interval(spec["scale"])
    check(0 <= scale.lo <= scale.hi <= Q(1, 200) and 0 < scale.hi**2 <= number(torus["scale_sq"]))
    check(spec["kernel"] in ("free", "uniform") and spec["scope"] in ("passing", "minima", "all"))
    if spec["scope"] == "all":
        prior = radiative.interval(source["scale"])
        check(
            "pick" not in spec
            and r["all_phases"]
            and prior.lo <= scale.lo
            and scale.hi <= prior.hi,
            "Нужно покрытие всех фаз на всём запрошенном интервале",
        )
    cut, stop = spec["cut"], spec["stop"]
    check(type(cut) is int and max(16, group.order + source["extra"]) <= cut <= 192)
    check(type(stop) is int and 7 <= stop <= 11)
    if "step_ev" in spec:
        step = spec["step_ev"]
        check(type(step) is int and 1 <= step <= M <= step * 10**10)
    samples = [
        a
        for a in r["rows"]
        if spec["scope"] == "all"
        or (
            a["verdict"] == "passes"
            if spec["scope"] == "passing"
            else a["total"]["status"] == "minimum"
        )
    ]
    if "pick" in spec:
        pick = spec["pick"]
        check(isinstance(pick, list) and all(type(x) is int for x in pick))
        samples = [a for a in samples if a["id"] == pick]
        check(len(samples) == 1)
    check(samples, "Нет моделей для выбранной проверки")
    t = Clock(
        table,
        (turn.p + turn.q) / 2,
        scale,
        gain * number(probe["fraction"]),
        R * 10**18,
        coupling(G).lo * M**4,
        (H / M) ** 4,
        2 * f,
        matter(cap, scale.hi, group, f),
        spec["kernel"] == "uniform",
    )
    return samples, t, background(group, vc["coupling"], t), coefficients(G, group.order, scale.hi)


def evaluate(s, c, t):
    if s["axis"] is None:
        return compare(c, t, s["d"])
    return assess(c, t, s["d"], s["axis"])


def bound(s, c, t, step, mass):
    # Binary search is a convenience only. Recheck the entire half-line
    # for the reported upper bound, without relying on monotonic verdicts.
    def check_at(v):
        test = replace(t, height=t.height * (v / mass) ** 4, weight=t.weight * (mass / v) ** 4)
        return evaluate(s, c, test)

    a, b = 0, ceil(mass / step)
    while b - a > 1:
        mid = (a + b) // 2
        if check_at(Q(mid * step))["status"] == "excluded":
            b = mid
        else:
            a = mid
    proof = check_at(Q(b * step))
    if proof["status"] != "excluded":
        return None
    return {"upper_ev": b * step, "proof": proof}


def analyze(row, t, spec):
    s = compile_spectrum(row, t.scale.power(2), spec["source"]["sign"], spec["cut"], spec["stop"])
    info = {"id": list(row["id"]), "dimension": row["dimension"], "spectrum": deepcopy(s)}
    if s["status"] != "bounded":
        return info | {"status": "open", "by": "spectrum"}
    if s["axis"] is None:
        c = pair_bounds(s, t.scale.hi)
    else:
        c = estimates(s, t.scale.hi, Q(1, 8), Q(5, 2), Q(1, 4))
        if c is None:
            c = estimates(s, t.scale.hi, Q(1, 10), Q(9, 5), Q(1, 8))
    if c is None:
        return info | {"status": "open", "by": "well"}
    info.update(evaluate(s, c, t))
    if info["status"] == "excluded" and "step_ev" in spec:
        limit = bound(s, c, t, spec["step_ev"], number(spec["mass_ev"]))
        if limit:
            info["limit"] = limit
    return info


def study(spec):
    samples, t, back, constant = setup(spec)
    sign = spec["source"]["sign"]
    tests = []
    for row in samples:
        if spec["scope"] == "all" and row["total"]["status"] != "minimum":
            tests.append(instability(row, t, sign, back, number(spec["matter_ev"])))
        else:
            tests.append(analyze(row, t, spec))
    counts = Counter(a["status"] for a in tests)
    return {
        "format": FORMAT,
        "input": deepcopy(spec),
        "energy": str(t.energy),
        "signal": str(t.signal),
        "height": str(t.height),
        "weight": str(t.weight),
        "matter_order": t.order,
        "matter": list(map(str, t.background)),
        "slope": str(t.slope),
        "counts": dict(sorted(counts.items())),
        "rows": tests,
        "gravity": gravity(tests, constant, sign),
        "status": "excluded" if not counts["open"] else "partial" if counts["excluded"] else "open",
    }


def generate(z, request):
    check(
        z.get("format") == radiative.FORMAT
        and isinstance(request, dict)
        and "source" not in request
    )
    return study(request | {"source": z["input"]})


def observe(z, extra):
    check(z.get("format") == FORMAT and isinstance(extra, dict) and extra and "source" not in extra)
    return study(z["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не совпадают нелинейные оценки сигнала часов")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    print("Итог", z["status"], z["counts"])
    for r in z["rows"]:
        if r["status"] == "open" or len(z["rows"]) == 1:
            print("Код", r["id"], r["status"])
    for n, q in z["gravity"]["dimensions"].items():
        print(
            "Окружностей",
            n,
            "µ ниже",
            q["upper_ev"],
            "эВ",
            "приведённая шкала ниже",
            q["minimal"]["reduced_ev"],
            "эВ",
        )


def main(argv):
    from . import exposure_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "exposure",
        "Нелинейные ограничения из длительности и контраста измерений часов",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=exposure_lean,
    )
