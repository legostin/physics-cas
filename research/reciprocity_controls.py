"""Independent substitution, exhaustive geometry and support checks for 074."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations, product

from physics_cas.contrast import dot
from physics_cas.reciprocity import study
from physics_cas.reciprocity_fit import supported
from physics_cas.reciprocity_rows import check, parse

from .reciprocity_inputs import FOUR, geometry, hidden, materials


def enumerate_wraps():
    """Use actual binary occupations and differentiate the two copies separately."""
    multiplicity = Counter()
    choices = list(product((0, 1), repeat=4))
    tests = 0
    for a, b in product((-1, 0, 1), repeat=2):
        for selections in product(choices, repeat=3):
            tests += 1
            signs = []
            for i, j, k, l in selections:
                # Each track is exp(±t) cosh(t)^(-a), including the flat case a=0.
                # Its Taylor terms through order two on a single axis.
                left = (1 - a) * (i + j) - 2 * i * j
                right = (1 - b) * (k + l) - 2 * k * l
                cross = (i - j) * (k - l)
                if left or right or not cross:
                    break
                signs.append(cross)
            if len(signs) == 3:
                check((a, b) == (1, 1))
                multiplicity["mix" + "".join("P" if x == signs[0] else "N" for x in signs)] += 1
    return tests, dict(multiplicity)


def independent(q, spec, name, fit, signals):
    # Recover physical variables instead of multiplying compiled LP columns.
    t, u = map(Q, (fit["calibration"], fit["weight"]))
    z = [(1 - u) * a + u * b for a, b in zip(*signals, strict=True)]
    n = len(z)
    C = [[Q(0)] * n for _ in range(n)]
    for idx, v in zip(q.indices, map(Q, fit["nuisance"]), strict=True):
        if len(idx) == 1:
            z[idx[0]] = v
        else:
            i, j = idx
            C[i][j] = v
            if q.symmetric:
                C[j][i] = v

    def point(key):
        return tuple(
            Q(spec["bodies"][key].get(k, 0)) + t * Q(spec.get("shift", {}).get(key, {}).get(k, 0))
            for k in spec["fields"]
        )

    def value(src, body):
        return sum(
            x * (2 * y + dot(c, point(src))) for x, y, c in zip(point(body), z, C, strict=True)
        )

    worst = Q(0)
    for probe in q.probes:
        s, k = probe.name.split("__")
        i, j = spec["pairs"][k]
        worst = max(worst, abs(value(s, i) - value(s, j) - probe.value) / probe.width)
    check(worst == Q(fit["upper"]), name)
    return worst


def material_table():
    g = geometry()
    nuclear = g["parameters"]["nuclear"]["bodies"]
    return {
        "fields": ["qcd", "alpha"],
        "bodies": g["bodies"],
        "shift": {key: {"qcd": str(Q(v["qcd"]) / 10)} for key, v in nuclear.items()},
        "sources": g["source"],
        "pairs": g["pairs"],
    }


def verify_profiles(result):
    model = parse(result["input"])
    table = material_table() if "geometry" in result["input"] else result["input"]
    for k, r in result["hypotheses"].items():
        independent(model, table, k, r, model.targets[k])
        a, b = [Q(x[0]) for x in r["signals"]]
        candidates = [
            Q(strong) * (-1 if k[-1] == "N" else 1) / (1 - w + (1 if k[-2] == "P" else -1) * w)
            for w, strong in product((Q(22, 100), Q(24, 100)), (5, 7))
        ]
        check((a, b) == (min(candidates), max(candidates)) and r["tight"])


def subset_test(result):
    p = parse(result["input"])
    key = result["best"]
    h = result["hypotheses"][key]
    active = result["design"]["saturated"]
    live = tuple(z for z in p.probes if z.name in active)
    t, u = map(Q, (h["calibration"], h["weight"]))
    target = tuple((1 - u) * i + u * j for i, j in zip(*p.targets[key], strict=True))
    n = result["design"]["minimal"]
    checks = {}
    for count in (n - 1, n):
        bins = Counter()
        groups = []
        for rows in combinations(live, count):
            value = supported(replace(p, probes=rows), (target, target), t).cost
            bins[str(value)] += 1
            if value == Q(result["upper"]):
                groups.append([z.name for z in rows])
        check(count != n - 1 or set(bins) == {"0"})
        check(count != n or result["required"] in groups)
        checks[str(count)] = {"values": dict(bins), "attaining_at_witness": groups}
    return checks


def witness(src, penalty=1):
    # A single feasible matrix at t=0 and z_QCD=5 already bounds the
    # robust optimum above. No search over the other profiles is needed.
    spec = hidden(src)
    if penalty != 1:
        spec["widths"] = {
            z.name: penalty if z.name.startswith(src + "__") else 1 for z in parse(spec).probes
        }
    p = parse(spec)
    target = (Q(5), Q(1), Q(0))
    row = supported(p, (target, target), Q(0)).report()
    independent(p, spec, src, row, (target, target))
    return row


def alternatives(best):
    cases = {k: witness(k) for k in materials() if k != "Be"}
    check(max(Q(v["upper"]) for v in cases.values()) < best)
    penalties = {str(k): witness("Be", k) for k in (1, 10**3, 10**6, 10**9)}
    check(Q(penalties["1"]["upper"]) >= best > Q(penalties["1000"]["upper"]))
    return {"other": cases, "penalty": penalties}


def closure(result):
    # Independent formula: invert the two composition differences and
    # contract with the *opposite* source, instead of fitting a matrix.
    table = material_table()

    def point(key):
        pair = table["bodies"][key]
        return Q(pair["qcd"]) + Q(table["shift"][key]["qcd"]), Q(pair["alpha"])

    def sub(x, y):
        return x[0] - y[0], x[1] - y[1]

    def det(x, y):
        return x[0] * y[1] - x[1] * y[0]

    A, B = [point(k) for k in ("Sun", "Earth")]
    u, v = sub(point("Be"), point("V")), sub(point("V"), point("Pt"))
    weights = [det(A, v), det(u, A), -det(B, v), -det(u, B)]
    x = 2 * abs(det(u, v) * dot(sub(A, B), (Q(5), Q(1)))) / sum(map(abs, weights))
    check(x == Q(result["lower"]))
    return {
        "normalized": {
            k: str(v / sum(map(abs, weights))) for k, v in zip(FOUR, weights, strict=True)
        },
        "ratio": str(x),
    }


def injection(r):
    for key in ("bare", "injected"):
        rows = r[key]["hypotheses"]
        check([k for k, v in rows.items() if v["status"] != "refuted"] == ["mixPPP"])
        check(rows["mixPPP"]["upper"] == "0")
    check(all(v["status"] == "relaxed_fit" for v in r["missing"]["hypotheses"].values()))
    base = r["injected"]["predictions"]
    check(r["later"]["predictions"] == r["changed"]["predictions"] == base and base["count"] == 52)
    check(not r["later"]["validation"]["failed"])
    check(set(r["changed"]["validation"]["failed"]) == {"Sun__TA6V_PtRh"})
    outlier = next(iter(r["changed"]["validation"]["check"].values()))
    check(outlier["tight"] and Q(outlier["lower"]) > 49)
    for k, band in r["later"]["input"]["later"].items():
        lo, hi = map(Q, base["bands"][k])
        check(lo <= Q(band[0]) <= hi)
    return {"held": base["count"], "changed": outlier["lower"]}


def controls(r):
    total, counts = enumerate_wraps()
    survey = r["survey"]
    g = survey["generator"]
    check(total == g["total"] and sum(counts.values()) == g["surviving"])
    check(counts == {k: v["copies"] for k, v in g["profiles"].items()})
    for k in (
        "survey",
        "single",
        "unrestricted",
        "electron",
        "third",
        "injected",
        "bare",
        "null",
        "missing",
    ):
        verify_profiles(r[k])
    check(all(r[k]["upper"] == "0" for k in ("single", "unrestricted", "electron")))
    check(r["third"]["design"]["minimal"] == 8 and survey["design"]["minimal"] == 4)
    checks = {k: subset_test(r[k]) for k in ("survey", "third")}
    options = checks["third"]["8"]["attaining_at_witness"]
    check(len(options) == 2)
    for keys in options:
        if keys != r["third"]["required"]:
            reduced = study(hidden("Be") | {"widths": dict.fromkeys(keys, 1)})
            check(reduced["lower"] == r["third"]["lower"] and reduced["tight"])
    return {
        "assignments": total,
        "counts": counts,
        "closure": closure(survey),
        "subsets": checks,
        "sources": alternatives(Q(r["third"]["lower"])),
        "injection": injection(r),
    }
