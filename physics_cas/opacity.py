"""Compare electromagnetic response and the gravitational scale over radius intervals."""

import json
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from . import exposure, lab, poles, torus
from .casimir_shells import upper
from .evolve_model import exp_box
from .levels_models import number
from .opacity_cover import cover, envelope, table
from .opacity_frames import UNIT
from .opacity_uniform import uniform
from .radiative import interval

FORMAT = "physics-cas/opacity/1"


def check(ok):
    if not ok:
        raise ValueError("Проверьте модель, источник шкал и допуски opacity")


@dataclass(frozen=True)
class Setup:
    m: Q
    minimum: Q
    momentum: Q
    reach: tuple
    probe: Q
    stiffness: Q
    threshold: Q
    direct: Q
    fraction: Q


def setup(s):
    keys = {
        "electron_ev",
        "gravity_floor",
        "momentum_floor",
        "reach",
        "probe",
        "stiffness",
        "inverse_alpha",
        "absorption",
        "direct",
        "fraction",
        "strategy",
        "max_degree",
        "depth",
        "axes",
    }
    check(isinstance(s, dict) and s.keys() in (keys | {"geometry"}, keys | {"source", "sectors"}))
    m = interval(s["electron_ev"])
    check(1 <= m.lo <= m.hi <= 10**15)
    g, k, q, b, a, l, D, f = (
        number(s[x])
        for x in (
            "gravity_floor",
            "momentum_floor",
            "probe",
            "stiffness",
            "inverse_alpha",
            "absorption",
            "direct",
            "fraction",
        )
    )
    check(1 <= g <= 10**10 and 0 <= k <= 10**10 and 0 < q <= 1 and 0 < b <= 10**6)
    check(1 <= a <= 10**6 and 0 < l <= 10**6 and 0 <= D <= 10**6 and 0 < f <= 10)
    reach = poles.levels(s["reach"], 8)
    check(reach[0] == 1 and tuple(sorted(reach)) == reach and reach[-1] <= 100)
    check(s["strategy"] in ("plain", "centered", "weighted"))
    for key, lo, hi in (("max_degree", 1, 24), ("depth", 0, 8), ("axes", 0, 16)):
        check(type(s[key]) is int and lo <= s[key] <= hi)
    return Setup(m.hi, g, k, reach, q, b, 3 * a * l, D, f)


@lru_cache(maxsize=10)
def parent(text):
    s = json.loads(text)
    check(s.get("scope") == "all")
    z = exposure.study(s)
    a = torus.study(s["source"]["source"])
    check(z["status"] == "excluded" and a["status"] == "embedded")
    return z, a


def shapes(s):
    if "geometry" in s:
        g = s["geometry"]
        check(
            isinstance(g, dict)
            and g.keys() == {"dimension", "wrapped", "gravity", "log_radius", "momentum_ev"}
        )
        n, d = g["dimension"], g["wrapped"]
        check(type(n) is int and type(d) is int and 1 <= d <= n <= 40)
        return (
            None,
            number(g["gravity"]),
            d,
            number(g["log_radius"]),
            [(n, number(g["momentum_ev"]), None)],
        )
    source = s["source"]
    check(isinstance(source, dict))
    z, a = parent(lab.encode(source))
    sectors = s["sectors"]
    check(
        isinstance(sectors, list)
        and sectors
        and all(type(k) is str and k in a["sectors"] for k in sectors)
    )
    check(len(set(sectors)) == len(sectors))
    mask = a["sectors"][sectors[0]]
    check(mask and all(a["sectors"][k] == mask for k in sectors))
    check(all(0 <= i < a["copies"] for i in mask))
    delta = 2 * interval(source["scale"]).hi ** 2
    groups = []
    for n in sorted({v["dimension"] for v in z["rows"]}):
        xs = [v for v in z["rows"] if v["dimension"] == n]
        M = max(v["limit"]["upper_ev"] for v in xs)
        check(z["gravity"]["dimensions"][str(n)]["upper_ev"] == M)
        groups.append((n, Q(M), len(xs)))
    return mask, number(source["gravity"]), len(mask), delta, groups


def study(s):
    p = setup(s)
    mask, G, d, delta, groups = shapes(s)
    a = s["axes"] or d
    check(1 <= a <= min(d, 16) and 0 <= delta <= Q("1/10") and Q("1e-21") <= G <= Q("1/10"))
    check(s["max_degree"] <= (24 if a <= 9 else 16))
    r = upper(exp_box(2 * delta).hi, UNIT)
    tested, entries = table(
        a, s["max_degree"], s["strategy"], p.probe, p.stiffness, p.direct, p.threshold, r, p.reach
    )
    rows = []
    for n, M, ncases in groups:
        check(1 <= M <= 10**20)
        e = envelope(n, G, M, p.m, p.minimum, p.momentum)
        res = cover(e, entries, s["depth"])
        status = "excess" if res["fraction"] and Q(res["fraction"]) <= p.fraction else "open"
        model = uniform(n, d, G, M, p) if mask is None else None
        if model and model.get("crossing") and res["fraction"]:
            check(Q(res["fraction"]) > Q(model["crossing"][0]))
        rows.append(
            {
                "dimension": n,
                "momentum_ev": str(M),
                "cases": ncases,
                "envelope": e.record(),
                "search": res,
                "flat": model,
                "status": status,
            }
        )
    check(rows)
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "gravity": str(G),
        "mask": deepcopy(mask),
        "axes": a,
        "wrapped": d,
        "log_radius": str(delta),
        "mass_sq_ratio": str(r),
        "ratio_limit": str(p.threshold),
        "positive": tested,
        "kept": len(entries),
        "rows": rows,
        "status": "excess" if all(v["status"] == "excess" for v in rows) else "open",
    }


def generate(data, extra):
    check(
        data.get("format") == exposure.FORMAT and isinstance(extra, dict) and "source" not in extra
    )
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
    print("Прямой обмен и поляризация фотона", z["status"])
    for r in z["rows"]:
        value = r["search"]["fraction"]
        print(
            "Измерений",
            r["dimension"],
            "доля гравитационной шкалы",
            float(Q(value)) if value else "—",
            r["status"],
        )


def main(argv):
    from . import opacity_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "opacity",
        "Проверка поляризации фотона до гравитационной шкалы",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=opacity_lean,
    )
