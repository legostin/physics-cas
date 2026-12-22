"""Study 022. Rebuild both sides at high precision without the search code."""

import argparse
import tomllib
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from mpmath import mp

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/mixtures"
CASES = ("decca", "finite", "relaxation")
FORMAL = ("decca", "finite")
LEMMAS = tuple("Mixtures." + s for s in ("dual", "extremes", "threshold", "endpoints", "total"))


def experiment(name):
    if name not in CASES:
        raise ValueError(name)
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text())


def val(x):
    q = Fraction(x)
    return mp.mpf(q.numerator) / q.denominator


def check(ok):
    if not ok:
        raise ArithmeticError("Не прошла независимая проверка исследования 022")


def inside(x, band):
    a, b = map(val, band)
    check(a - mp.eps * 10**30 <= x <= b + mp.eps * 10**30)


class Check:
    def __init__(self, report):
        spec = report["input"]["mixtures"]
        self.rows = [tuple(map(val, row)) for row in spec["samples"]]
        self.M = val(spec["rate"])
        self.ts = [r - self.rows[0][0] for r, _, _ in self.rows]
        self.low, self.high = map(val, spec["window"])
        self.start, self.end = map(val, spec["support"]) if "support" in spec else (0, None)
        self.profiles = [list(map(val, z)) for z in spec.get("profiles", [])]
        self.target = val(spec["target"])
        self.probes = [(val(r) - self.rows[0][0], val(e)) for r, e in spec["probes"]]

    def witness(self, w, cap=None):
        modes = [(val(z["rate"]), val(z["weight"])) for z in w["modes"]]
        v, o = val(w["vector"]), val(w["offset"])
        check(v >= 0 and (cap is None or v <= cap))
        for m, a in modes:
            check(a > 0 and m > 0 and m >= self.start and (self.end is None or m <= self.end))
        drop = sum(
            -a * mp.expm1(-m * self.ts[-1]) for m, a in modes if m <= self.low or m >= self.high
        )
        profile = list(map(val, w.get("profile_weights", [])))
        check(len(profile) == len(self.profiles) and all(abs(u) <= 1 for u in profile))

        def pred(t):
            return mp.fsum(a * mp.exp(-m * t) for m, a in [*modes, (self.M, -v)])

        for j, (_, y, e) in enumerate(self.rows):
            z = (
                o
                + pred(self.ts[j])
                + sum(u * f[j] for u, f in zip(profile, self.profiles, strict=True))
            )
            check(abs(z - y) <= e)
            if "readings" in w:
                inside(z, w["readings"][j])
        if "drop" in w:
            inside(drop, w["drop"])
        return drop, [pred(t) for t, _ in self.probes]

    def dual(self, case, cap):
        cert = case["certificate"]
        pivots = cert["pivots"]
        t = self.ts
        rows = [[mp.mpf(1)] * len(t)]
        line = [mp.exp(-z * self.M) for z in t]
        if cap is None:
            rows += [line, [z * v for z, v in zip(t, line, strict=True)]]
        coeff = [val(q) if q is not None else 0 for q in cert["fixed"]]
        solution = mp.lu_solve(
            mp.matrix([[r[i] for i in pivots] for r in rows]),
            mp.matrix([-mp.fdot(r, coeff) for r in rows]),
        )
        for i, x in zip(pivots, solution, strict=True):
            coeff[i] = x
        for a, band in zip(coeff, cert["weights"], strict=True):
            inside(a, band)
        check(abs(sum(coeff)) < mp.mpf("1e-80"))
        value = sum(
            max((y - e) * a, (y + e) * a) for a, (_, y, e) in zip(coeff, self.rows, strict=True)
        )
        value += sum(abs(mp.fdot(coeff, f)) for f in self.profiles)
        price = mp.fdot(coeff, line)
        if cap is None:
            check(abs(price) < mp.mpf("1e-80"))
        else:
            value += cap * max(0, price)
        inside(value, cert["budget"])
        if case["status"] == "REJECTED":
            check(value < 0)
        else:
            check(value <= val(case["upper"]) + mp.mpf("1e-75"))

        # Verify the entire interval partition. Rebuild derivative ranges from
        # both endpoints, not from samples inside a grid of rates.
        start = self.start
        tiny = mp.mpf("1e-72")
        for l, r, method in sorted(cert["cover"], key=lambda entry: val(entry[0])):
            a, b = val(l), val(r) if r is not None else None
            check(a == start and (b is None or a < b))
            start = b
            off = (b is not None and b <= self.low) or a >= self.high
            check(off or (a >= self.low and b is not None and b <= self.high))
            c = coeff.copy()
            if off and case["objective"] == "drop":
                c[0] -= 1
                c[-1] += 1

            def derivatives(m, order, t=t, c=c):
                return [
                    v * (-s) ** order * (mp.exp(-m * s) if m is not None else int(s == 0))
                    for v, s in zip(c, t, strict=True)
                ]

            for order in range(3):
                left, right = derivatives(a, order), derivatives(b, order)
                if order == 0:
                    check(min(sum(left), sum(right)) >= -tiny)
                if method == "range" and order == 0:
                    check(sum(map(min, left, right)) >= -tiny)
                    break
                if order == 1:
                    first, last = sum(left), sum(right)
                    if method in ("increasing", "decreasing"):
                        check(
                            sum(map(min, left, right)) >= -tiny
                            if method == "increasing"
                            else sum(map(max, left, right)) <= tiny
                        )
                        break
                if order == 2:
                    if method == "concave":
                        check(sum(map(max, left, right)) <= tiny)
                    else:
                        check(method in ("convex_up", "convex_down"))
                        check(sum(map(min, left, right)) >= -tiny)
                        check(first >= -tiny if method == "convex_up" else last <= tiny)
        check(start == self.end)
        return value

    def attained(self, face):
        # Independent four-variable system, without differences or determinants.
        r, s = self.start, self.end
        d = self.ts[-1]

        def row(t):
            return [mp.exp(-m * t) for m in (r, s)] + [-mp.exp(-self.M * t), 1]

        i, j, k = face["active"]
        check(0 < i < j < k == len(self.ts) - 1)
        matrix = [row(self.ts[q]) for q in (i, j, k)]
        matrix.append([-mp.expm1(-d * r), -mp.expm1(-d * s), 0, 0])
        targets = [
            self.rows[q][1] + sign * self.rows[q][2] for q, sign in ((i, 1), (j, -1), (k, -1))
        ]
        sol = mp.lu_solve(mp.matrix(matrix), mp.matrix([*targets, self.target]))
        for z, band in zip(sol, [*face["weights"], face["minimum"], face["offset"]], strict=True):
            inside(z, band)
        margins = [
            e - abs(mp.fdot(sol, row(t)) - y)
            for t, (_, y, e) in zip(self.ts, self.rows, strict=True)
        ]
        check(min(margins) > -mp.mpf("1e-80"))
        check(all(abs(margins[q]) < mp.mpf("1e-80") for q in (i, j, k)))
        check(
            min(z for n, z in enumerate(margins) if n not in (i, j, k))
            >= val(face["inactive_slack"])
        )
        return mp.nstr(sol[2], 24)

    def run(self, out):
        summary, models = {}, {}
        for case in out["cases"]:
            name = case["cap"]
            cap = val(name) if name != "free" else None
            bound = self.dual(case, cap)
            record = {
                "status": case["status"],
                "pieces": len(case["certificate"]["cover"]),
                "rounds": len(case["trace"]),
                "dual": mp.nstr(bound, 15),
            }
            if case["status"] != "REJECTED":
                drop, models[name] = self.witness(case["witness"], cap)
                check(0 <= bound - drop < mp.mpf("0.000001"))
                record["model"] = mp.nstr(drop, 15)
                check(
                    (drop >= self.target and case["target"] == "ATTAINABLE")
                    or (bound < self.target and case["target"] == "EXCLUDED")
                )
            summary[name] = record
        check(len(out["comparisons"]) == len(models) * (len(models) - 1) // 2)
        for pair in out["comparisons"]:
            a, b = (models[k] for k in pair["models"])
            diff = [x - y for x, y in zip(a, b, strict=True)]
            margin, i, j = max(
                (abs(diff[i] - diff[j]) - 2 * (self.probes[i][1] + self.probes[j][1]), i, j)
                for i, j in combinations(range(len(a)), 2)
            )
            check(abs(val(pair["margin"]) - margin) < mp.mpf("1e-16"))
            check(pair["separated"] == (margin > 0))
            inside(abs(diff[i] - diff[j]), pair["delta"])
            check(
                list(map(val, pair["points"]))
                == [self.rows[0][0] + self.probes[k][0] for k in (i, j)]
            )
        th = out["threshold"]
        drop, _ = self.witness(th["witness"], val(th["upper"]))
        check(drop >= self.target and val(th["lower"]) <= val(th["upper"]))
        if th.get("construction"):
            w = th["construction"]
            check(self.witness(w, val(w["upper"]))[0] >= self.target)
        if face := th.get("attained"):
            summary["attained"] = self.attained(face)
        summary["threshold"] = [mp.nstr(val(th[k]), 16) for k in ("lower", "upper")]
        return summary


def controls(reports):
    with mp.workdps(100):
        return {k: Check(v).run(v["mixtures"]) for k, v in reports.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reports = {}
    source = tomllib.loads((EXAMPLES.parent / "layered/decca.toml").read_text())["layered"]
    for name in CASES:
        data = experiment(name)
        if name in FORMAL:
            check(data["mixtures"]["samples"] == source["readings"])
        run = exchange.experiment(data)
        reports[name] = run.report
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        again = exchange.replay(path)
        if name in FORMAL:
            proof = run.certificate()
            check(again.certificate() == proof)
            if args.verify:
                verify(
                    proof + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                    theorem=THEOREM,
                    also=LEMMAS,
                )
            write_file(args.output / f"{name}.lean", proof)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
