"""Offline controls for study 030. Reconstruct bounds by eliminating d^n directly."""

import argparse
import tomllib
from bisect import bisect_left, bisect_right
from dataclasses import replace
from fractions import Fraction as Q
from itertools import pairwise, product
from pathlib import Path

from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.universal import LEMMAS, audit, certificate, transfer
from physics_cas.universal_audit import verify_shape
from physics_cas.universal_fit import project
from physics_cas.universal_search import describe, parse, run
from physics_cas.universal_shape import matrix, solve

ROOT = Path(__file__).resolve().parents[1]
CASES = ("calibration", "central", "transfer", "rotation")


def spec(name):
    return tomllib.loads((ROOT / "examples/universal" / f"{name}.toml").read_text())


def check(ok):
    if not ok:
        raise ValueError("Не пройдена контрольная проверка universal")


def direct(system, factor, law):
    """For exact x with unit gain, use t=d^n, all pairs and no projection cuts."""
    k, n = law.k, law.n
    (a,) = law.powers
    lo, hi = (d**n for d in system.scale[-1])
    lower = [(0, 0)]
    upper = []
    for r in system.rows:
        x = r.x[0][0]
        for dst, y in ((lower, r.y[0] / factor), (upper, r.y[1] * factor)):
            dst.append((y**k / x**a, y ** (k - n) * x ** (n - a)))
    for (u, v), (w, z) in product(lower, upper):
        if u > w:
            hi = min(hi, (v - z) / (u - w))
        elif u < w:
            lo = max(lo, (v - z) / (u - w))
        elif v < z:
            return None
        if lo > hi:
            return None
    return max(u * lo - v for u, v in lower) ** n * lo ** (k - n), min(
        u * hi - v for u, v in upper
    ) ** n * hi ** (k - n)


def recount(bands, stats):
    starts = sorted(a for a, b in bands.values())
    ends = sorted(b for a, b in bands.values())
    check(max(bisect_right(starts, x) - bisect_left(ends, x) for x in starts) == stats["joint"])
    d = describe(bands, set(bands), True)
    witnesses = sorted(bands[k] for k in d["partition"])
    check(len(witnesses) == stats["constants"])
    check(all(x[1] < y[0] for x, y in pairwise(witnesses)))
    check(all(any(a <= x <= b for _, x in witnesses) for a, b in bands.values()))


def controls(reports):
    check(reports["transfer"]["details"]["31"]["shared"]["passed_test"] == ["electric"])
    check(reports["calibration"]["details"]["3"]["shared"]["passed_test"] == ["new"])
    r = reports["rotation"]
    p, laws, systems = parse(r["input"])
    train = {s.name for s in systems if s.part == "train"}
    result = {
        "train": len(train),
        "test": len(systems) - len(train),
        "rows": sum(len(s.rows) for s in systems),
    }
    delta = Q(1, 10**8)
    wider = []
    for s in systems:
        l, h = s.scale[-1]
        wider.append(replace(s, scale=(s.scale[0], (l - delta, h + delta))))
    checked = {}
    for i in (16, 150):
        bands = {}
        enlarged = {}
        for s, t in zip(systems, wider, strict=True):
            pair = direct(s, p.factor, laws[i])
            check(pair == project(laws[i], s, p.factor)[0][1])
            if pair is not None:
                bands[s.name] = pair
            outer = project(laws[i], t, p.factor)[0][1]
            if outer is not None:
                enlarged[s.name] = outer
        stats = r["laws"][i]["shared"]
        check(describe(bands, train) == stats)
        recount(bands, stats)
        checked[str(i)] = {"systems": len(systems), "expanded": describe(enlarged, train)}
    result["independent_projection"] = checked
    result["shape_sensitivity"] = {}
    for group, factor, name in [(systems, q, str(q)) for q in (Q(1), Q(6, 5), Q(4, 3), Q(3, 2))] + [
        (wider, p.factor, "expanded")
    ]:
        values = {}
        for mode in (
            ("monotone", "bounded", "baseline") if name == "expanded" else ("monotone", "baseline")
        ):
            item = solve(*matrix(group, factor, mode))
            verify_shape(group, factor, mode, item)
            values[mode] = item["size"]
        result["shape_sensitivity"][name] = values
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reports = {}
    for name in CASES:
        r = transfer(reports["central"], spec("target")) if name == "transfer" else run(spec(name))
        reports[name] = audit(r)
        proof = certificate(r)
        if args.verify:
            verify(proof, theorem=THEOREM, also=LEMMAS)
        write_file(args.output / f"{name}.lean", proof)
        write_file(args.output / f"{name}.json", encode(r))
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
