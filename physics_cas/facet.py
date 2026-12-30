"""Global and ray thresholds for a diagonal inverse-power correction."""

import json
from copy import deepcopy
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q
from math import gcd, prod

from . import escape, lab
from .casimir_shells import check
from .escape_bounds import check_setup, face
from .facet_seed import propose
from .facet_series import compare
from .facet_windows import crossings
from .levels_models import number
from .vacuum_series import Box

FORMAT = "physics-cas/facet/1"


def read_prices(parent):
    """Reverse a list of equivalent exponents on the zero-trace hyperplane."""
    check(parent["input"]["mode"] == "powers")
    s = parent["input"]
    p = s["power"]
    a = [Q(0)] * parent["n"]
    for row, price in zip(s["powers"], s["prices"], strict=True):
        w = list(map(number, row))
        low = min(w)
        i = w.index(max(w))
        check(all(x - low == p * int(j == i) for j, x in enumerate(w)))
        a[i] += number(price)
    check(min(a) > 0)
    return a, p


def parameters(s):
    check(isinstance(s, dict) and isinstance(s.get("mode"), str))
    common = {"mode", "cut", "scale"}
    if "depth" in s:
        check(type(s["depth"]) is int and 1 <= s["depth"] <= 32 and s["mode"] == "search")
        common.add("depth")
    if s["mode"] == "transfer":
        check(set(s) == common | {"source", "grid"})
        check(isinstance(s["source"], dict) and s["source"].get("mode") == "powers")
        a, p = read_prices(escape.study(s["source"]))
    else:
        check(s["mode"] in {"anchor", "search"})
        check(
            set(s) == common | {"prices", "power", "grid" if s["mode"] == "search" else "squares"}
        )
        check(isinstance(s["prices"], list) and 2 <= len(s["prices"]) <= 24)
        a = list(map(number, s["prices"]))
        p = s["power"]
    n = len(a)
    cut = s["cut"]
    check_setup(n, p, cut)
    check(
        n <= 24
        and min(a) > 0
        and all(max(x.numerator.bit_length(), x.denominator.bit_length()) <= 256 for x in a)
    )
    order = sorted(range(n), key=a.__getitem__)
    values = tuple(a[i] for i in order[:-1])
    if s["mode"] == "anchor":
        shape = s["squares"]
        check(
            isinstance(shape, list)
            and len(shape) == n - 1
            and all(type(x) is int and 1 <= x <= 10**12 for x in shape)
        )
        g = gcd(*shape)
        shape = tuple(x // g for x in shape)
        check(n <= 5 or min(shape) * cut <= 65536)
    else:
        grid = s["grid"]
        check(type(grid) is int and 1 <= grid <= 10**9)
        if n > 5:
            grid = min(grid, 65536 // cut)
        shape = propose(values, p, grid)
    return a, order, values, shape, p, cut


def rays(values, p, cut):
    total = Q(0)
    out = []
    for k, price in enumerate(values, 1):
        total += price
        c = face(k, p, cut)[2].scale(k)
        out.append(
            {
                "size": k,
                "cost": str(total),
                "cube": c.record(),
                "ratio": c.scale(1 / total).record(),
            }
        )
    return out


def decimal_between(a, b):
    """A short finite decimal strictly inside a nonempty rational interval."""
    check(a < b)
    q = 1
    while True:
        x = Q((a * q) // 1 + 1, q)
        if x < b:
            return x
        q *= 10


def witness(order, rows, sample, scale):
    n = len(order)
    direct = next((t for t in rows if Q(t["ratio"][0]) > scale), None)
    start = [Q(1)] * n
    velocity = [Q(-1)] * n
    if direct:
        k = direct["size"]
        price = Q(direct["cost"]) * scale
        coeff = Box(price, price) - Box(*map(Q, direct["cube"]))
    else:
        k = n - 1
        smallest = min(t["square"] for t in sample["axes"])
        for i, t in zip(order[:-1], sample["axes"], strict=True):
            start[i] = Q(t["square"], smallest)
        start[order[-1]] = 1 / prod(start)
        coeff = Box(*map(Q, sample["price"])).scale(scale) - Box(*map(Q, sample["value"]))
    for i in order[k:]:
        velocity[i] = Q(k, n - k)
    check(coeff.hi < 0 and prod(start) == 1 and sum(velocity) == 0)
    return {
        "first": order[:k],
        "velocity": list(map(str, velocity)),
        "squares": list(map(str, start)),
        "leading": coeff.record(),
        "form": "through" if all(t == 1 for t in start) else "offset",
    }


def study(s):
    a, order, values, shape, p, cut = parameters(s)
    if "depth" in s:
        check(len(a) <= 8 and len(set(values)) == 2)
    rows = rays(values, p, cut)
    raylo = max(Q(t["ratio"][0]) for t in rows)
    rayhi = max(Q(t["ratio"][1]) for t in rows)
    sample = compare(values, shape, p, cut)
    same = Q(rows[-1]["cube"][1]) / (len(values) * values[0])
    lower = max(raylo, Q(sample["ratio"][0]))
    upper = min(same, Q(sample["dual"]))
    check(0 < lower <= upper)
    synth = s["scale"] == "separate"
    example = decimal_between(rayhi, lower) if rayhi < lower else None
    uniform = values[0] == values[-1]
    check(not uniform or example is None)
    common = {
        "format": FORMAT,
        "input": deepcopy(s),
        "prices": list(map(str, a)),
        "n": len(a),
        "power": p,
        "order": order,
        "removed": order[-1],
        "rays": rows,
        "straight": [str(raylo), str(rayhi)],
        "face": sample,
        "fallback": str(same),
        "critical": [str(lower), str(upper)],
        "gap": "equal" if uniform else "strict",
        "separator": str(example) if example else None,
    }
    if synth and example is None:
        return deepcopy(common | {"scale": None, "status": "none" if uniform else "open"})
    scale = example if synth else number(s["scale"])
    check(scale > 0)
    radial = "escape" if scale < raylo else "rise" if scale > rayhi else "open"
    status = (
        "escape"
        if scale < lower
        else "confined"
        if scale > upper
        else "bounded"
        if scale == upper
        else "open"
    )
    common.update(
        status=status,
        radial=radial,
        scale=str(scale),
        hidden=status == "escape" and radial == "rise",
    )
    if status == "escape":
        common["path"] = witness(order, rows, sample, scale)
    if common["hidden"] and "depth" in s:
        common["crossings"] = crossings(values, p, cut, scale, shape, s["depth"])
    return deepcopy(common)


def generate(z, extra):
    check(isinstance(extra, dict) and set(extra) == {"cut", "grid", "scale"})
    parent = escape.audit(z)
    return study({"mode": "transfer", "source": parent["input"], **extra})


def observe(z, extra):
    check(isinstance(extra, dict) and extra and not extra.keys() & {"source", "mode"})
    return study(audit(z)["input"] | extra)


def audit(z):
    check(isinstance(z, dict) and z.get("format") == FORMAT and "input" in z)
    r = study(z["input"])
    check(lab.encode(z) == lab.encode(r))
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def decimal_interval(bounds):
    def fmt(x, rounding):
        q = Q(x)
        with localcontext() as c:
            c.prec = 12
            c.rounding = rounding
            return str(Decimal(q.numerator) / Decimal(q.denominator))

    return f"[{fmt(bounds[0], ROUND_FLOOR)}, {fmt(bounds[1], ROUND_CEILING)}]"


def summary(r):
    print("Радиусов", r["n"], "результат", r["status"])
    print("Порог по прямым из нуля", decimal_interval(r["straight"]))
    print("Порог по всем формам", decimal_interval(r["critical"]))
    if r["scale"]:
        print("Общий множитель", r["scale"], "прямые из нуля", r["radial"])
    if r.get("hidden"):
        print("Все прямые из нуля проходят проверку. Найден уход со смещением.")
    if "path" in r:
        print("Начальные квадраты радиусов", *r["path"]["squares"])
        print("Скорости их логарифмов", *r["path"]["velocity"])
    if "crossings" in r:
        for key in ("lower", "upper"):
            pts = r["crossings"][key]
            if pts:
                print(
                    "Граница отношения квадратов радиусов", decimal_interval([t["q"] for t in pts])
                )
    if r["separator"] and r["scale"] != r["separator"]:
        print("Множитель для контрпримера", r["separator"])


def main(argv):
    from . import facet_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "facet",
        "Проверить разные коэффициенты радиусов",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=facet_lean,
    )
