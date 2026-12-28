"""Look for a signed relation between two channels, uniformly in initial data."""

import json
from decimal import ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q

from . import lab, vacuum
from .levels_models import number
from .mixing_bounds import rows
from .mixing_cover import check
from .virial_model import guard

FORMAT = "physics-cas/virial/1"


def charges(spec):
    d = spec["D"]
    check(isinstance(d, list) and len(d) == 2)
    a, b = map(number, d)
    check(a <= b and a * b > 0)
    direction = 1 if a > 0 else -1
    src = spec["charges"]
    check(isinstance(src, list) and 1 <= len(src) <= 128)
    check(all(isinstance(v, list) and len(v) == 4 for v in src))
    values = [tuple(map(number, z)) for z in src]
    # Allow the four coordinates to vary independently in their hulls.
    q, A, m, h = zip(*values, strict=True)
    check(min(q) > 0 and min(m) > 0)
    check(min(q) * min(abs(a), abs(b)) > max(direction * x for x in A))
    out = []
    for D in sorted({a, b}, key=abs):
        s = max(q) * abs(D) - min(direction * x for x in A)
        delta = min(m) * abs(D) - max(direction * x for x in h)
        check(delta > 0 and s > 0)
        out.append({"D": str(D), "s": str(s), "delta": str(delta)})
    return (a, b), direction, out


def interpolate(u, v, t):
    return u + t * (v - u)


def triples(table):
    """Increasing disjoint windows, alternating one-sided limits, shared offset."""
    items = sorted(enumerate(table), key=lambda it: it[1].t)
    window = {k: (r.t - r.width, r.t + r.width) for k, r in items}
    for j, y in items:
        m, n = window[j]
        parity = [k for k, r in items if r.group == y.group and r.side == -y.side]
        left = [(k, *window[k], y.side * (y.y - table[k].y)) for k in parity if window[k][1] < m]
        right = [(k, *window[k], y.side * (y.y - table[k].y)) for k in parity if n < window[k][0]]
        for i, l, h, u in left:
            for k, r, q, v in right:
                if max(u, v) <= 0:
                    continue
                lo, hi = (m - h) / (q - h), (n - l) / (r - l)
                gap = interpolate(u, v, lo if u <= v else hi)
                if gap <= 0:
                    continue
                t = max(m, min(n, (l + q) / 2))
                yield (i, j, k), lo, hi, gap, (t - l) * (q - t)


def exposure(table, keys, lo, hi, rate):
    if rate == 0:
        return Q(0)
    x, y, z = [table[i].width ** 2 for i in keys]
    return rate * (y + interpolate(x, z, hi if z >= x else lo))


def opening(spec, table):
    data = spec["readings"]
    check(isinstance(data, list) and 3 <= len(data) <= len(table))
    limits = {}
    for entry in data:
        check(isinstance(entry, list) and len(entry) == 3)
        k, a, b = entry
        check(type(k) is int and 0 <= k < len(table) and k not in limits)
        x, y = number(a), number(b)
        check(x <= y)
        limits[k] = (x, y)
    return limits


def ceiling(limits, keys, lo, hi, sign):
    i, j, k = keys
    x, z = [min(sign * v for v in limits[n]) for n in (i, k)]
    y = max(sign * v for v in limits[j])
    return y - interpolate(x, z, lo if x <= z else hi)


def search(table, guarded, direction, coefficients, kind, limits):
    M, P, R = map(Q, (guarded["curvature"], guarded["product"], guarded["response"]))
    rate = Q(0) if kind == "same" else Q(guarded["clock"])
    loss, variation = map(Q, (guarded["loss"], guarded["variation"]))
    ends = [(Q(r["s"]), Q(r["delta"])) for r in coefficients]
    count = forced = opened = 0
    top = []
    conflict = None
    for keys, lo, hi, gap, W in triples(table):
        count += 1
        if 2 * gap <= ends[-1][0] * M * W:
            continue
        cost = exposure(table, keys, lo, hi, rate)
        if cost >= gap:
            continue
        # Freeze the cosine product at the middle of the entire span.
        # Only its change multiplies the unknown absolute clock level.
        x, y = table[keys[0]], table[keys[-1]]
        span = y.t - x.t + x.width + y.width
        penalty = 2 * P
        if loss <= 1:
            penalty = min(penalty, loss * (gap - cost) + variation * span)
        # On a positive bracket, the smallest admissible |Delta| and
        # largest |s| give a lower bound. Their product with the bracket
        # is a concave quadratic in |D|, minimized at an endpoint.
        values = [d * (2 * (gap - cost - penalty) - s * M * W) / R for s, d in ends]
        floor = min(values)
        if floor <= 0:
            continue
        limit = ends[-1][0] * M * W / 2
        trigger = limit + 2 * P
        if loss < 1:
            trigger = min(trigger, (limit + variation * span) / (1 - loss))
        trigger += cost
        check(trigger < gap)
        sign = direction * table[keys[1]].side
        forced += 1
        item = {
            "rows": list(keys),
            "weight": [str(lo), str(hi)],
            "gap": str(gap),
            "spread": str(W),
            "exposure": str(cost),
            "span": str(span),
            "cosine": str(penalty),
            "sign": sign,
            "bounds": list(map(str, values)),
            "minimum": str(floor),
            "trigger": str(trigger),
            "clock_room": str((gap - trigger) / 2),
            "gravity_room": str(floor / 2),
        }
        if limits and all(i in limits for i in keys):
            opened += 1
            cap = ceiling(limits, keys, lo, hi, sign)
            item["ceiling"] = str(cap)
            if cap < floor and (conflict is None or floor - cap > conflict[0]):
                conflict = (floor - cap, item)
        top.append((floor, keys, item))
        if len(top) > 16:
            top = sorted(top, reverse=True)[:8]
    out = {
        "turns": count,
        "forced": forced,
        "strongest": [v[2] for v in sorted(top, reverse=True)[:8]],
    }
    if limits is not None:
        check(opened, "Нет полной тройки с установленным знаком и показаниями")
        out["tested"] = opened
        if conflict is not None:
            out["conflict"] = conflict[1]
    return out


def study(spec):
    check(isinstance(spec, dict))
    keys = {"charges", "data", "D", "exposure"}
    if "sector" in spec:
        keys |= {"sector", "upper"}
    elif "finite" in spec:
        keys |= {"finite", "response"}
    else:
        keys.add("quadratic")
    allow = keys | {"readings"}
    if "quadratic" not in spec:
        allow.add("region")
    check(keys <= spec.keys() <= allow and spec["exposure"] in ("same", "centroid"))
    if "region" in spec:
        check(isinstance(spec["region"], list))
    table = rows(spec["data"])
    check(len(table) <= 256)
    limits = opening(spec, table) if "readings" in spec else None
    ends, direction, coeff = charges(spec)
    z = guard(spec, ends)
    out = {"format": FORMAT, "input": spec, "guard": z, "charges": coeff, "direction": direction}
    if z["well"]["status"] == "open":
        check(limits is None, "Не доказана граница области движения")
        return out | {"status": "unresolved"}
    plan = search(table, z, direction, coeff, spec["exposure"], limits)
    status = "predicted" if plan["forced"] else "unresolved"
    if limits is not None:
        status = "refuted" if "conflict" in plan else "unresolved"
    return out | {"status": status, "plan": plan}


def generate(parent, request):
    check(
        parent.get("format") == vacuum.FORMAT
        and isinstance(request, dict)
        and isinstance(request.get("sector"), dict)
        and "source" not in request["sector"]
    )
    return study(request | {"sector": request["sector"] | {"source": parent["input"]}})


def observe(parent, extra):
    check(
        parent.get("format") == FORMAT
        and parent["status"] == "predicted"
        and isinstance(extra, dict)
        and extra.keys() == {"readings"}
        and "readings" not in parent["input"]
    )
    return study(parent["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не подтверждается прогноз по кривизне")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Итог", report["status"])
    print("Область", report["guard"]["well"]["status"])
    plan = report.get("plan")
    if plan:
        print("Троек с однозначным прогнозом", plan["forced"], "из", plan["turns"])
        for row in plan["strongest"]:
            value = Q(row["minimum"])
            with localcontext() as ctx:
                ctx.prec, ctx.rounding = 9, ROUND_FLOOR
                lower = Decimal(value.numerator) / Decimal(value.denominator)
            relation = "≥" if row["sign"] == 1 else "≤ −"
            print(*row["rows"], "C(g)", relation + str(lower))
        if "conflict" in plan:
            print("Противоречие в строках", *plan["conflict"]["rows"])


def main(argv):
    from . import spectral_cli, virial_lean

    return spectral_cli.main(
        argv,
        "virial",
        "Связь кривизны двух сигналов без подбора фаз",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=virial_lean,
    )
