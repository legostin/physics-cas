"""Eliminate the volume terms of wrapped periodic towers by exact Fourier contrasts."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache

from . import lab, torus
from .levels_models import number
from .shield_fourier import Group
from .tension_ewald import bounds
from .tension_rank import expand, search, spaces
from .torus_masks import solve

FORMAT = "physics-cas/tension/1"


def check(ok):
    if not ok:
        raise ValueError("Проверьте геометрию, направления и обрезание в режиме tension")


@lru_cache(maxsize=12)
def parent(text):
    z = torus.study(json.loads(text))
    check(z["status"] == "embedded")
    return z


def setup(s):
    common = {"wraps", "local", "orientation", "limit", "order", "cut", "depth", "scale"}
    check(isinstance(s, dict) and s.keys() in (common | {"source"}, common | {"scheme"}))
    top = number(s["scale"]) ** 2
    check(0 < top <= Q("1/40000") and number(s["scale"]) > 0)
    check(s["wraps"] in ("sectors", "both", "plus", "minus"))
    check(s["local"] in ("matched", "both") and s["orientation"] in ("signed", "same"))
    for k, lo, hi in (("limit", 1, 10), ("order", 1, 14), ("cut", 24, 96), ("depth", 0, 384)):
        check(type(s[k]) is int and lo <= s[k] <= hi)
    check(s["order"] >= s["limit"])
    if "source" in s:
        src = s["source"]
        check(
            isinstance(src, dict) and src.get("include") is True and top <= number(src["scale_sq"])
        )
        r = parent(lab.encode(src))
        group = Group.parse(src["scheme"])
        choices = r["products"]["masks"]
        sectors = sorted(set(r["signs"].values()))
    else:
        group = Group.parse(s["scheme"])
        check(group.order <= 20 and s["wraps"] != "sectors")
        choices = solve(group, True)["masks"]
        sectors = []
    selected = {"plus": [1], "minus": [-1], "sectors": sectors, "both": [-1, 1]}[s["wraps"]]
    check(selected)
    signs = tuple(sorted(selected, key=lambda a: len(choices[str(a)]["subset"])))
    data = [choices[str(t)] for t in signs]
    check(all(z["count"] and 0 < len(z["subset"]) <= 16 for z in data))
    masks = tuple(tuple(z["subset"]) for z in data)
    tensions = (-1, 1) if s["local"] == "both" else signs
    return group, signs, masks, tensions, top


def study(s):
    g, signs, masks, tensions, x = setup(s)
    order, limit, cut, depth = (s[t] for t in ("order", "limit", "cut", "depth"))
    image = deepcopy(spaces(g, masks, limit))
    rows = expand(g, masks, order, limit, cut, depth, x)
    result = search(rows, tensions, x, s["orientation"])
    data = []
    for sign, m in zip(signs, masks, strict=True):
        full, tail = bounds(len(m), cut)
        data.append(
            {
                "sign": sign,
                "mask": list(m),
                "dimension": len(m),
                "norm": str(full),
                "tail": str(tail),
            }
        )
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "scheme": g.record(),
        "x_max": str(x),
        "sectors": data,
        "tensions": list(tensions),
        "spaces": image,
        "rows": rows,
        "search": result,
        "status": "separated" if result["witness"] else "open",
    }


def generate(z, extra):
    check(z.get("format") == torus.FORMAT and isinstance(extra, dict) and "source" not in extra)
    return study(extra | {"source": z["input"]})


def observe(z, extra):
    check(z.get("format") == FORMAT and isinstance(extra, dict) and extra and "source" not in extra)
    return study(z["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Разделение формы и объёма", report["status"])
    print("Ранги по порядкам", [p["rank"] for p in report["spaces"]])
    w = report["search"]["witness"]
    if w:
        print("Степень", w["order"], "нижний коэффициент", f"{float(Q(w['lower'])):.7g}")


def main(argv):
    from . import spectral_cli, tension_lean

    return spectral_cli.main(
        argv,
        "tension",
        "Отделить вклад формы тора от локальных членов объёма",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=tension_lean,
    )
