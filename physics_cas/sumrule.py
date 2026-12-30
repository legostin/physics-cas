"""Test charged spectra and electromagnetic form factors without choosing a profile."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from math import floor

from . import lab, poles
from .casimir_shells import PI, lower, upper
from .levels_models import number
from .radiative import interval
from .sumrule_bounds import UNIT, isolated, multiplicity, search
from .sumrule_shells import frames

FORMAT = "physics-cas/sumrule/1"


def check(condition):
    if not condition:
        raise ValueError("Проверьте исходный спектр, интервалы и допуски sumrule")


def setup(spec):
    common = {
        "electron_ev",
        "inverse_alpha",
        "stiffness",
        "max_degree",
        "direct",
        "limits_ev",
        "axes",
        "strategy",
        "vp_fraction",
        "tolerance",
    }
    check(isinstance(spec, dict) and spec.keys() in (common | {"geometry"}, common | {"source"}))
    electron = interval(spec["electron_ev"])
    check(1 <= electron.lo <= electron.hi <= 10**15)
    alpha = number(spec["inverse_alpha"])
    stiff = number(spec["stiffness"])
    fraction = number(spec["vp_fraction"])
    tol = number(spec["tolerance"])
    check(1 <= alpha <= 10**6 and 0 < stiff <= 10**6 and 0 <= fraction <= 1 and 0 < tol < 1)
    axes, cut = spec["axes"], spec["max_degree"]
    check(type(axes) is int and 0 <= axes <= 16 and type(cut) is int and 1 <= cut <= 10)
    check(spec["strategy"] in ("single", "combine"))
    edges = spec["limits_ev"]
    check(
        isinstance(edges, list)
        and 1 <= len(edges) <= 12
        and sorted(set(edges)) == edges
        and all(type(x) is int and 1 <= x <= 10**18 for x in edges)
    )
    direct = poles.levels(spec["direct"], 24)
    check(direct[0] == 0 and tuple(sorted(direct)) == direct and direct[-1] <= 10**6)
    return electron, lower(1 / (alpha * PI.hi), UNIT), stiff, fraction, tol, direct


@lru_cache(maxsize=6)
def parent(text):
    return poles.study(json.loads(text))


def cases(spec):
    if "source" in spec:
        source = spec["source"]
        check(isinstance(source, dict) and source.get("channel") == "tower" and "sectors" in source)
        z = parent(lab.encode(source))
        for r in z["rows"]:
            yield r["dimension"], r["wrapped"], interval(r["kk_ev"])
    else:
        t = spec["geometry"]
        check(isinstance(t, dict) and t.keys() == {"wrapped", "kk_ev"})
        d = t["wrapped"]
        check(type(d) is int and 1 <= d <= 40)
        yield None, d, interval(t["kk_ev"])


def rigidity(groups, start, D):
    # With no charged partner the trace must vanish. Re-evaluate the
    # sharpest necessary stiffness for the supplied cap on direct strength.
    if 4 * start >= 1:
        return Q(0)
    v = Q(0)
    for f in groups:
        v = max(v, (1 - 4 * start) * (f.count - f.loss * D) / (4 * start * f.squares))
    return v


def scan(spec, params, n, d, mass):
    electron, alpha, stiff, fraction, tol, direct = params
    check(1 <= mass.lo <= mass.hi <= 10**18)
    axes = spec["axes"] or d
    check(1 <= axes <= min(d, 16))
    r = upper((mass.hi / electron.lo) ** 2, UNIT)
    loop = 5 * alpha / 24
    weight = 5 * alpha**2 * fraction / 72
    edges = spec["limits_ev"]
    top = min(spec["max_degree"], floor((edges[-1] / electron.hi) ** 2 / (4 * r)))
    groups = tuple(frames(axes, top, r, stiff))
    rows = []
    for E in edges:
        start = upper((electron.hi / E) ** 2, UNIT)
        used = tuple(v for v in groups if 4 * v.degree * r * start <= 1)
        dual = search(used, start, loop, weight, spec["strategy"])
        charges = multiplicity(used, start, direct)
        for x, b in zip(charges, direct, strict=True):
            x["stiffness_min_empty"] = str(lower(rigidity(used, start, b) / r))
        gap = isolated(used, start)
        floor_a = Q(dual["lower"])
        rows.append(
            {
                "edge_ev": E,
                "inverse_s": str(start),
                "degree": used[-1].degree if used else 0,
                "charges": charges,
                "isolated": gap,
                "magnetic": dual,
                "required_cancellation": str(max(Q(0), floor_a - tol)),
                "status": "excess" if floor_a > tol else "open",
            }
        )
    # A constant ground state of m_e² + stiffness * (-Laplacian) is an
    # explicit example with no light charged excitations when this holds.
    threshold = lower(electron.lo**2 + stiff * mass.lo**2)
    return {
        "dimension": n,
        "wrapped": d,
        "axes": axes,
        "kk_ev": mass.record(),
        "mass_sq_ratio": str(r),
        "vector_weight": str(loop),
        "vp_weight": str(weight),
        "uniform_first_sq_ev": str(threshold),
        "frames": [f.record() for f in groups],
        "windows": rows,
        "status": "excess" if any(v["status"] == "excess" for v in rows) else "open",
    }


def study(spec):
    params = setup(spec)
    rows = [scan(spec, params, *data) for data in cases(spec)]
    check(rows)
    return {
        "format": FORMAT,
        "input": deepcopy(spec),
        "rows": rows,
        "status": "excess" if all(t["status"] == "excess" for t in rows) else "open",
    }


def generate(data, extra):
    check(data.get("format") == poles.FORMAT and isinstance(extra, dict) and "source" not in extra)
    return study(extra | {"source": data["input"]})


def observe(data, extra):
    check(
        data.get("format") == FORMAT and isinstance(extra, dict) and extra and "source" not in extra
    )
    return study(data["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    print("Поправки к магнитному моменту при заданных каналах", z["status"])
    for r in z["rows"]:
        print("Направлений", r["axes"])
        for t in r["windows"]:
            print(
                "Край в эВ",
                t["edge_ev"],
                "нижняя граница двух вкладов",
                f"{float(Q(t['magnetic']['lower'])):.6g}",
                t["status"],
            )


def main(argv):
    from . import spectral_cli, sumrule_lean

    return spectral_cli.main(
        argv,
        "sumrule",
        "Совместные ограничения на перенос импульса и заряженные состояния",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=sumrule_lean,
    )
