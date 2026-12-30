"""Find protected directions and diagnose mixed responses of a translated spectrum."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache

from . import lab, tension, vacuum
from .levels_models import number
from .polygon_orbit import check, hilbert, identify, orbit
from .polygon_response import classify, critical
from .shield_fourier import Group

FORMAT = "physics-cas/polygon/1"


@lru_cache(maxsize=12)
def parent(text):
    return tension.study(json.loads(text))


@lru_cache(maxsize=8)
def inherited(text):
    return vacuum.study(json.loads(text))["coupling"]


def setup(s):
    keys = {"scale", "masks", "degree", "coupling"}
    check(isinstance(s, dict) and s.keys() in (keys | {"scheme"}, keys | {"source"}))
    lam = number(s["scale"])
    check(0 < lam <= Q(1, 2) and lam.denominator < 10**20)
    check(type(s["degree"]) is int and 1 <= s["degree"] <= 160)
    check(isinstance(s["masks"], list) and len(s["masks"]) <= 64)
    masks = []
    q = s["coupling"]
    if "source" in s:
        z = parent(lab.encode(s["source"]))
        check(lam**2 <= Q(z["x_max"]))
        g = Group.parse(z["scheme"])
        masks = [v["mask"] for v in z["sectors"]]
        if q == "inherit":
            t = z["input"].get("source", {}).get("source")
            check(isinstance(t, dict), "Для переноса связи нужна цепочка от vacuum")
            q = inherited(lab.encode(t))
    else:
        g = Group.parse(s["scheme"])
    check(2 <= g.order <= 62)
    check(isinstance(q, list) and len(q) == 2)
    a, b = map(number, q)
    check(a <= b and all(max(abs(v.numerator), v.denominator) < 10**20 for v in (a, b)))
    masks += s["masks"]
    check(masks)
    for v in masks:
        check(isinstance(v, list) and v and all(type(i) is int and 0 <= i < g.order for i in v))
        check(v == sorted(set(v)))
    check(len(set(map(tuple, masks))) == len(masks))
    return g, masks, 4 * lam**2, (a, b)


def study(s):
    g, masks, h, d = setup(s)
    split = identify(g)
    r = {
        "format": FORMAT,
        "input": deepcopy(s),
        "scheme": g.record(),
        "geometry": split,
        "coupling": [str(t) for t in d],
        "status": "outside",
    }
    if split is None:
        return r
    m = split["sides"]
    rows = [orbit(g, split, k) for k in masks]
    strength = (-d[1], -d[0]) if split["swap"] else d
    edge = critical(m, h)
    pair = classify(m, h, strength, edge)
    ch = pair["status"]
    if any(v["status"] == "broken" for v in rows):
        status = "broken"
    elif any(v["status"] == "open" for v in rows) or ch == "open":
        status = "open"
    else:
        status = "protected" if ch == "zero" else "mixed"
    physical = None
    if status in ("protected", "mixed"):
        physical = {"negative": -1, "positive": 1, "zero": 0}[ch] * (1 if split["swap"] else -1)
    algebra = hilbert(m, s["degree"]) | {
        "applies": all(v["orbit"] == v["permutations"] for v in rows)
    }
    return r | {
        "masks": rows,
        "algebra": algebra,
        "root": edge,
        "response": pair,
        "chi_sign": physical,
        "status": status,
    }


def generate(z, extra):
    check(z.get("format") == tension.FORMAT and isinstance(extra, dict) and "source" not in extra)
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


def summary(r):
    print("Многоугольники и смешивание", r["status"])
    if r["geometry"]:
        print("Сторон", r["geometry"]["sides"], "подмножества", [v["status"] for v in r["masks"]])
        print("Связанный отклик", r["response"]["status"], "знак по χ", r["chi_sign"])
        if r["response"]["lower"]:
            v = r["response"]
            print("Граница в осях A,B", v["lower"], "× (4λ²)^", v["power"])


def main(argv):
    from . import polygon_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "polygon",
        "Найти скрытые симметрии подторов и проверить смешивание",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=polygon_lean,
    )
