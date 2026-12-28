"""Cross-check transfer, then run diagnostics outside the frozen protocol."""

from fractions import Fraction as Q
from itertools import combinations
from math import atan, cos, sin, tau

from physics_cas import relay
from physics_cas import relay_fit as fit
from physics_cas.relay_fit import check


def physical(w, t):
    # Ordinary arithmetic in the original (product) coordinates. Only an
    # independent numerical cross-check, never a proof of an interval.
    def value(p, T):
        angle = tau * float((t - Q(w["reference"])) / Q(T))
        return cos(angle) * float(Q(p[0])) + sin(angle) * float(Q(p[1]))

    x, y = value(w["p"], w["slow"]), value(w["q"], w["fast"])
    a = atan(float(Q(w["tangent"])))
    return (cos(a) * x - sin(a) * y) * (sin(a) * x + cos(a) * y)


def pairs(table, lower, upper, err, all_times):
    # Test each projected necessary/sufficient endpoint directly. O(n) at
    # the reported optima, independently of the primal/dual LP solver.
    for k, inner in ((lower, False), (upper, True)):
        left, right = [], []
        for row, t in table:
            allowed = row.gate(k)
            if all_times:
                a, b = (t.lo, t.hi) if inner else (t.a, t.b)
            else:
                a, b = (t.b, t.a) if inner else (t.hi, t.lo)
            left.append(allowed.low - a)
            right.append(allowed.high - b)
        gap = max(left) - min(right)
        check(gap == 0 or not k and gap < 0)
        if inner:
            check(max(left) <= err <= min(right))


def comparison(spec, channel, name):
    gates, _, tol, waves, _, _ = relay.parse(spec)
    rows = relay.readings(spec["observations"][name])
    total = 0

    def verify(entry, values, signal):
        nonlocal total
        check(Q(entry["range_error"]) <= tol)
        for kind in ("some", "every"):
            lower, upper = map(Q, entry[kind]["required"])
            pairs(values, lower, upper, Q(entry[kind]["level_at_upper"]), kind == "every")
            for k in gates:
                gate = entry[kind]["gates"][str(k)]
                check(
                    gate["status"]
                    == ("refuted" if k < lower else "possible" if k >= upper else "unresolved")
                )
            total += 1
        # Explicit sufficient affine point and dual lower bounds. Rebuild
        # the dual constraints using the sign of the original residual.
        affine = entry["affine"]
        slope = Q(affine["slope"])
        for branch in affine["branches"]:
            balance = cost = scale = moment = 0
            for i, side, text in branch["dual"]:
                row = rows[i]
                price = Q(text)
                check(price >= 0)
                sign = (-1) ** side
                a = branch["sign"] * sign
                instant = row.r if a > 0 else row.l
                band = fit.trace(signal, row.l, row.r, tol)
                shift = band.hi if sign == 1 else -band.lo
                cost += price * (sign * row.y - row.rounding - shift)
                balance += price * sign
                scale += price * row.sigma
                moment += price * a * (instant - signal.wave.reference)
            check(balance == 0 and moment <= 0 and scale <= 1 and cost == Q(branch["lower"]))
        lo, hi = map(Q, affine["required"])
        check(lo == min(Q(v["lower"]) for v in affine["branches"]))
        tilt = fit.Signal(signal.wave, signal.response, slope)
        b = Q(affine["level_at_upper"])
        for row in rows.values():
            t = fit.trace(tilt, row.l, row.r, tol)
            gate = row.gate(hi)
            check(t.b + b >= gate.low and t.a + b <= gate.high)

    empty = fit.Extrema(*[Q(0)] * 4)
    verify(
        channel["null"],
        [(r, empty) for r in rows.values()],
        fit.Signal(next(iter(waves.values())), Q(0)),
    )
    for k, m in channel["models"].items():
        w = waves[k]
        raw = spec["models"][k]
        centers = {key: physical(raw, (r.l + r.r) / 2) for key, r in rows.items()}
        for key, mid in centers.items():
            lo, hi, _, _ = map(Q, m["inferred"]["extrema"][key])
            check(float(lo) - 1e-10 <= mid <= float(hi) + 1e-10)
        for coef, entry in m["fixed"].items():
            sig = fit.Signal(w, Q(coef))
            verify(entry, [(r, fit.trace(sig, r.l, r.r, tol)) for r in rows.values()], sig)
            if all(r.l == r.r for r in rows.values()):
                points = [
                    (float(r.y) - float(Q(coef)) * centers[i], float(r.sigma))
                    for i, r in rows.items()
                ]
                need = max((a - b) / (u + v) for a, u in points for b, v in points)
                lo, hi = map(Q, entry["some"]["required"])
                check(float(lo) - 1e-10 <= need <= float(hi) + 1e-10)
    return {"rows": len(rows), "thresholds": total, "direct_evaluations": len(rows) * len(waves)}


def eliminate(rows, ranges):
    """All deletions of a fixed size, with their own optimum for the null."""

    def evaluate(count):
        failed = []
        by_pair = {}
        slopes = []
        for skip in combinations(rows, count):
            kept = {k: r for k, r in rows.items() if k not in skip}
            baseline, i, j = max(
                ((a.y - b.y - a.rounding - b.rounding) / (a.sigma + b.sigma), i, j)
                for i, a in kept.items()
                for j, b in kept.items()
            )
            item = fit.adverse(kept, ranges, baseline)
            if not item:
                failed.append({"deleted": list(skip), "baseline": str(baseline), "pair": [i, j]})
                continue
            proof = item[0]
            key = " ".join(proof["pair"])
            if key not in by_pair:
                by_pair[key] = {"n": 0, "bound": proof}
            by_pair[key]["n"] += 1
            slopes.append(min(map(Q, proof["slopes"].values())))
        return {
            "proved": len(slopes),
            "smallest": str(min(slopes)) if slopes else None,
            "by_pair": by_pair,
            "unproved": failed,
        }

    return {str(n): evaluate(n) for n in (0, 1, 2)}


def diagnose(r, standard):
    c = r["channels"]["E3_E2"]
    post = c["after_opening"]
    ranges = {k: m["inferred"]["extrema"] for k, m in c["models"].items()}
    rows = relay.readings(r["input"]["observations"]["E3_E2"])
    out = eliminate(rows, ranges)
    check(out["1"]["proved"] == 11 and out["0"]["proved"] == 1)
    check(post["adverse"] == [out["0"]["by_pair"]["r004 r007"]["bound"]])
    check(post["nonnegative"]["required"] == c["null"]["some"]["required"])
    if standard:
        check(out["2"]["proved"] == 54)
        (item,) = out["2"]["unproved"]
        check(item["deleted"] == ["r001", "r004"])
        rest = {k: v for k, v in rows.items() if k not in item["deleted"]}
        _, _, tol, waves, _, _ = relay.parse(r["input"])
        coeff = Q(1, 5)
        x = fit.analyze(fit.Signal(waves["a"], coeff), rest, [2], tol)
        check(Q(x["every"]["required"][1]) < Q(item["baseline"]))
        item["counterexample"] = {
            "a": str(coeff),
            "b": "0",
            "every": x["every"]["required"],
            "level": x["every"]["level_at_upper"],
        }
        # All rows again. A fitted coefficient and a fitted linear trend
        # together can beat the best control with a fitted trend.
        check(Q(post["nonnegative_affine"]["required"][1]) < Q(c["null"]["affine"]["required"][0]))
        check(
            all(
                Q(m["fixed"][c["profiles"]["mixPPP"]]["affine"]["required"][0])
                > Q(c["null"]["affine"]["required"][1])
                for m in c["models"].values()
            )
        )
    return out


def flipped(spec, c):
    """Deliberately reverse the fixed E3/E2 contrast after opening. No refit."""
    s = -Q(c["profiles"]["mixPPP"])
    rows = relay.readings(spec["observations"]["E3_E2"])
    _, _, tol, waves, _, _ = relay.parse(spec)
    out = {}
    for name, wave in waves.items():
        x = fit.Signal(wave, s)
        ext = {k: fit.trace(x, r.l, r.r, tol) for k, r in rows.items()}
        entry = {"coefficient": str(s)}
        for label, every in (("some", False), ("every", True)):
            bounds = fit.decision(rows, ext, [2], every)
            table = fit.faces(rows, ext, every, True)
            improvements = {}
            for key in rows:
                subset = {k: r for k, r in rows.items() if k != key}
                baseline = max(
                    (a.y - b.y) / (a.sigma + b.sigma)
                    for a in subset.values()
                    for b in subset.values()
                )
                need, level = fit.minimum({k: table[k] for k in subset})
                if need < baseline:
                    improvements[key] = {
                        "null": str(baseline),
                        "sufficient": str(need),
                        "level": str(level),
                    }
            entry[label] = {
                "required": bounds["required"],
                "level": bounds["level_at_upper"],
                "strict_improvement_after_dropping": improvements,
            }
        out[name] = entry
    return out
