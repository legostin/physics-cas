"""Inverse construction of periodic couplings on a flat torus of variable radii."""

import json
from copy import deepcopy
from fractions import Fraction as Q

from . import lab, shield, vacuum
from .levels_models import number
from .shield_fourier import Group
from .torus_masks import check, solve
from .torus_metric import kinetic

FORMAT = "physics-cas/torus/1"


def inherited(source, group, x):
    parent = vacuum.study(source)
    choice = next((row for row in parent["groups"] if row["scheme"] == group.record()), None)
    check(
        choice is not None and choice["test"] == "passes" and choice["status"] == "unresolved",
        "Для переноса нужна прошедшая необходимый тест группа",
    )
    check(x <= number(source["limit"]) ** 2)
    sh = shield.study(source["source"])
    z = sh["response"]
    check(z["frame"] == vacuum.FRAME and "geometry" in source["source"])
    a = z["coefficients"]
    check(a["gravity"] == ["1/2", "1/2"])
    signs = {}
    for k, v in a.items():
        if k == "gravity":
            continue
        t, u = map(Q, v)
        check(t == -u and abs(u) == Q(1, 2))
        signs[k] = int(2 * u)
    return signs


def study(spec):
    base = {"scheme", "scale_sq", "mass", "include", "winding", "extra"}
    check(isinstance(spec, dict) and spec.keys() in (base | {"signs"}, base | {"source"}))
    g = Group.parse(spec["scheme"])
    check(2 <= g.order <= 32)
    x = number(spec["scale_sq"])
    check(x > 0)
    include = spec["include"]
    check(type(include) is bool and spec["mass"] in ("volume", "momentum"))
    winding, extra = spec["winding"], spec["extra"]
    check(type(winding) is int and 1 <= winding <= 32)
    check(type(extra) is int and 0 <= extra <= 128)
    if "source" in spec:
        signs = inherited(spec["source"], g, x)
    else:
        signs = spec["signs"]
    check(isinstance(signs, dict) and 1 <= len(signs) <= 32)
    check(all(isinstance(k, str) and k.isascii() and k.isidentifier() for k in signs))
    check(all(type(v) is int and abs(v) == 1 for v in signs.values()))
    r = {
        "format": FORMAT,
        "input": deepcopy(spec),
        "signs": dict(signs),
        "copies": g.order,
        "phases": [[str(x), str(y)] for x, y in g.nodes()],
    }
    if spec["mass"] == "volume":
        # At zero the visible mass has log response 0, while every
        # genuinely shifted copy has positive log response.
        i = next(k for k, p in enumerate(g.nodes()) if any(p))
        return r | {"status": "common", "other": i}
    metric = kinetic(g, x, extra, winding)
    m = solve(g, include)
    missing = [k for k, v in sorted(signs.items()) if not m["masks"][str(v)]["count"]]
    r |= {"kinetic": metric, "products": m, "missing": missing}
    if missing:
        return r | {"status": "gauge"}
    sectors = {k: m["masks"][str(v)]["subset"] for k, v in sorted(signs.items())}
    status = metric["status"]
    if status == "filled":
        status = "embedded"
    return r | {"sectors": sectors, "status": status}


def observe(parent, extra):
    check(parent.get("format") == FORMAT and isinstance(extra, dict) and len(extra) == 1)
    check(extra.keys() <= {"scale_sq", "include", "winding", "extra", "mass"})
    return study(parent["input"] | extra)


def generate(parent, spec):
    check(parent.get("format") == vacuum.FORMAT and isinstance(spec, dict))
    check(not {"signs", "source"} & spec.keys())
    return study({"source": parent["input"]} | spec)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(report) == lab.encode(r), "Не воспроизводится геометрия радиусов")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Итог", r["status"], "копий", r["copies"])
    if r.get("missing"):
        print("Нет нужных калибровочных коэффициентов", *r["missing"])
    if "sectors" in r:
        for k, v in r["sectors"].items():
            print(k, *v)
    if r["status"] == "embedded":
        m = r["kinetic"]
        print("Окружностей", m["total"], "нижняя граница", m["minimum"])
        if "extra" in m:
            a = m["extra"]
            print("Частоты", *a["wind"], "шаг", a["slope"])
            print(
                "Первая непостоянная сумма степеней логарифмов добавочных радиусов",
                a["power"]["order"],
            )


def main(argv):
    from . import spectral_cli, torus_lean

    return spectral_cli.main(
        argv,
        "torus",
        "Поиск периодических функций массы и калибровочных коэффициентов на торе",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=torus_lean,
    )
