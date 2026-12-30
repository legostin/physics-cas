"""Test a minimal gravity/gauge completion against a partial-wave unitarity budget."""

import json
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache
from math import floor

from . import lab, phase, torus
from .casimir_shells import check, upper
from .levels_models import number
from .poles_exact import MAXCUT
from .poles_lattice import Geometry, constants
from .poles_modes import Search, scan
from .radiative import interval
from .radiative_orbits import candidates
from .shield_fourier import Group

FORMAT = "physics-cas/poles/1"


def levels(data, limit):
    check(isinstance(data, list) and 1 <= len(data) <= limit)
    vals = tuple(map(number, data))
    check(len(set(vals)) == len(vals))
    return vals


def plan(spec):
    common = {
        "bins",
        "fractions",
        "step_ev",
        "steps",
        "retention",
        "targets_ev",
        "channel",
        "count",
        "weighting",
        "width",
    }
    check(
        isinstance(spec, dict)
        and spec.keys() in (common | {"geometry"}, common | {"source", "sectors"})
    )
    edges = levels(spec["bins"], 32)
    speeds = levels(spec["fractions"], 32)
    keep = levels(spec["retention"], 12)
    check(0 < min(edges) and max(edges) < 1 and min(speeds) >= 0 and max(speeds) < Q(1, 2))
    check(keep[0] == 1 and min(keep) > 0 and tuple(sorted(keep, reverse=True)) == keep)
    check(spec["channel"] in ("tower", "zero", "point", "bulk"))
    check(spec["count"] in ("cells", "theta") and spec["weighting"] in ("single", "nested"))
    width = number(spec["width"])
    check(0 <= width <= 1)
    if spec["channel"] in ("zero", "point"):
        speeds = (Q(0),)
    step, cap = spec["step_ev"], spec["steps"]
    check(type(cap) is int and type(step) is int and 1 <= cap <= 10**9 and 1 <= step <= 10**19)
    targets = spec["targets_ev"]
    check(
        isinstance(targets, list)
        and 1 <= len(targets) <= 32
        and all(type(k) is int and 1 <= k <= step * cap for k in targets)
    )
    check(sorted(set(targets)) == targets)
    if spec["count"] == "theta":
        check(
            cap <= 4096 and len(edges) * len(speeds) * cap <= 250000,
            "Уменьшите число окон для полного перебора",
        )
    if spec["weighting"] == "nested":
        speeds = tuple(sorted(set(speeds) | {Q(0)}))
    return Search(edges, speeds, spec["weighting"], width), step, cap, keep, targets


def basic(t):
    check(
        isinstance(t, dict)
        and t.keys() == {"dimension", "wrapped", "log_radius", "momentum_ev", "gravity"}
    )
    n, d = t["dimension"], t["wrapped"]
    check(type(n) is int and type(d) is int)
    return Geometry(n, d, interval(t["momentum_ev"]), number(t["log_radius"]), number(t["gravity"]))


@lru_cache(maxsize=8)
def parent(text):
    return phase.study(json.loads(text))


def derived(spec):
    """Keep only restrictions independent of the optical background slope."""
    src = spec["source"]
    z = parent(lab.encode(src))
    check(z["status"] == "bounded" and "reduction" in z)
    old = src["source"]
    ex = old["source"]
    config = ex["source"]
    prior = config["source"]
    a = torus.study(prior)
    sectors = spec["sectors"]
    check(
        isinstance(sectors, list)
        and 1 <= len(sectors) <= 32
        and all(isinstance(k, str) and k in a["sectors"] for k in sectors)
    )
    check(len(set(sectors)) == len(sectors))
    mask = a["sectors"][sectors[0]]
    check(all(a["sectors"][k] == mask for k in sectors))
    group = Group.parse(prior["scheme"])
    V = z["reduction"]
    gap = Q(V["contrast"])
    data = {"mask": mask, "contrast": str(gap), "skip": [], "cases": []}
    mass = interval(old["momentum_ev"])
    G = number(ex["gravity"])
    shapes = {}
    for row in V["cases"]:
        check(row["status"] == "bounded")
        c = row["id"]
        high = Q(row["high_amplitude"])
        whole = max(high, Q(row["global"]["amplitude"]))
        if gap > 2 * whole:
            data["skip"].append({"id": c, "amplitude": str(whole)})
            continue
        # If the large-scale component remains possible, pay for the whole
        # requested interval; no choice of optical slope is needed here.
        L = Q(row["cap"]) if gap > 2 * high else number(ex["scale"][1])
        models = list(candidates(group, config["extra"], config["winding"], c))
        check(len(models) == 1)
        _, blocks = models[0]
        n = row["dimension"]
        check(sum(v.group.order for v in blocks) == n)
        sizes = [upper(t.envelope(L), 10**14) for t in blocks]
        data["cases"].append(
            {
                "id": c,
                "dimension": n,
                "high": str(high),
                "scale": str(L),
                "logs": list(map(str, sizes)),
            }
        )
        shapes[n] = max(shapes.get(n, Q(0)), *sizes)
    check(shapes, "Нет геометрий после исключения по амплитуде")
    return data, [Geometry(n, len(mask), mass, d, G) for n, d in sorted(shapes.items())]


def study(spec):
    request = plan(spec)
    out = {"format": FORMAT, "input": deepcopy(spec)}
    if "geometry" in spec:
        systems = [basic(spec["geometry"])]
    else:
        out["origin"], systems = derived(spec)
    grids = [g.limits() for g in systems]
    scale, hc = constants(systems[0].gravity)
    found = []
    for g, grid in zip(systems, grids, strict=True):
        if spec["channel"] == "point":
            grid = replace(grid, d=0)
        if spec["channel"] == "bulk":
            grid = replace(grid, d=g.n)
        if spec["count"] == "theta":
            cut = floor((spec["steps"] * spec["step_ev"] / grid.lo) ** 2)
            check(
                max(grid.d, grid.p) <= 20 and cut <= MAXCUT,
                "Для точного ряда нужно до 20 координат в каждом блоке и до 90000 для квадрата нормы",
            )
            grid = replace(grid, cut=cut)
        result = scan(grid, scale, hc, request)
        found.append(result | {"delta": str(g.delta), "parent_wrapped": g.wrapped})
    return out | {
        "planck_sq_ev": scale.record(),
        "hbar_c_ev_fm": hc.record(),
        "rows": found,
        "status": "excess" if all(t["status"] == "excess" for t in found) else "open",
    }


def generate(data, extra):
    check(data.get("format") == phase.FORMAT and isinstance(extra, dict) and "source" not in extra)
    return study(extra | {"source": data["input"]})


def observe(data, extra):
    check(
        data.get("format") == FORMAT and isinstance(extra, dict) and extra and "source" not in extra
    )
    return study(data["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Не воспроизводится проверка по полюсам")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    print("Вклад полюсов", z["status"])
    for r in z["rows"]:
        print("Дополнительных измерений", r["dimension"], "поперечных", r["transverse"])
        if r["status"] == "excess":
            print(
                "Превышение в модели полюсов, верхняя энергия окна в эВ", r["search"][0]["first_ev"]
            )


def main(argv):
    from . import poles_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "poles",
        "Проверка интегрального резонансного вклада гравитонов",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=poles_lean,
    )
