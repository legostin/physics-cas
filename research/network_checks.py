"""Study 017. Independent vertex enumeration and replay of the signed-source fits."""

import argparse
import tomllib
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/network"
CASES = ("lunar", "without_llr", "fixed", "negative", "asymmetric", "flat", "three", "calibration")
LEMMAS = tuple(
    "Network." + v for v in ("weighted", "contract", "reciprocity", "split", "excluded", "lunar")
)


def experiment(name):
    base = {
        "asymmetric": "negative",
        "flat": "negative",
        "without_llr": "lunar",
        "fixed": "lunar",
    }.get(name, name)
    data = tomllib.loads((EXAMPLES / f"{base}.toml").read_text())
    obs = data["observations"]
    if name == "without_llr":
        del obs["llr"]
    if name == "fixed":
        del data["network"]["scales"]
    if name == "asymmetric":
        obs["by"]["band"] = ["2", "2"]
    if name == "flat":
        for key, value in zip(sorted(obs), (1, 0, 2, -1, 0, 1), strict=True):
            obs[key]["band"] = [str(value)] * 2
    return data


def require(test):
    if not test:
        raise ArithmeticError("Не прошёл контроль исследования 017")


def vertex(faces):
    """Solve four equations over fractions, independently of the CAS."""
    a = [list(row) + [rhs] for row, rhs in faces]
    for j in range(4):
        pivot = next((i for i in range(j, 4) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for i in range(4):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j], strict=True)]
    return tuple(r[-1] for r in a)


def limits():
    # The two Earth bands, two solar bands and the closed Gram condition.
    strips = [
        (("-3.30", "-1.90", 0, 0), "-9.1", "6.1"),
        (("-7.12", "-1.546", 0, 0), -330, 390),
        ((0, 0, "-5.13", "-.986"), -210, 210),
        ((0, 0, ".7", ".18"), -340, 180),
    ]
    faces = []
    for coeff, lo, hi in strips:
        row = tuple(map(F, coeff))
        faces.extend([(row, F(hi)), (tuple(-v for v in row), -F(lo))])
    gram = tuple(map(F, ("-.0356", "-.001332", ".0356", ".001332")))
    faces.append((gram, F(0)))

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True))

    points = set()
    for subset in combinations(faces, 4):
        p = vertex(subset)
        if p and all(dot(p, row) <= rhs for row, rhs in faces):
            points.add(p)

    def ends(row):
        values = [dot(p, row) for p in points]
        lo, hi = min(values), max(values)
        require(any(dot(p, row) == lo and dot(p, gram) < 0 for p in points))
        # A unique upper vertex, excluded by the flat test.
        top = [p for p in points if dot(p, row) == hi]
        require(len(top) == 1 and dot(top[0], gram) == 0 and top[0][:2] != top[0][2:])
        return lo, hi

    return len(points), ends(tuple(map(F, (".7", ".18", "-.7", "-.18")))), ends((0, 0, 0, -1))


def controls(runs):
    n, r, e = limits()

    def interval(lo, hi):
        return [
            {
                "lower": {"value": None if lo is None else str(lo), "included": lo is not None},
                "upper": {"value": str(hi), "included": False},
            }
        ]

    for name in ("lunar", "without_llr", "fixed"):
        report = runs[name]
        require(report["network"]["minimum"] == 0)
        (link,) = report["links"]
        require(link["mapping"]["swap"])
        require(link["intervals"] == interval(None if name == "without_llr" else r[0], r[1]))
        a, b = [F(link["coefficients"][key]) for key in ("B", "L")]
        require(a * F("-5.13") + b * F("-3.30") == F("-35.6"))
        require(a * F("-.986") + b * F("-1.90") == F("-1.332"))
        rows = report["forecasts"]
        factor = 1 if name == "fixed" else F(10, 9)
        require(
            rows["optical"]["intervals"]
            == interval(None if name == "without_llr" else factor * e[0], factor * e[1])
        )
        for k in ("B", "L"):
            require(rows[k]["status"] == "ONE_SIDED_RAY" and F(rows[k]["rays"]["1"]["slope"]) > 0)
        require(
            a * F(rows["B"]["rays"]["1"]["slope"]) + b * F(rows["L"]["rays"]["1"]["slope"]) == 0
        )
    pairwise = {}
    for case in ("negative", "asymmetric", "flat"):
        require(runs[case]["network"]["status"] == "INCOMPATIBLE")
        pairwise[case] = {}
        for a, b in combinations("ABC", 2):
            m = experiment(case)
            m["observations"] = {
                k: v for k, v in m["observations"].items() if v["source"] in (a, b)
            }
            model = exchange.experiment(m).report["network"]
            require(model["status"] == "COMPATIBLE")
            pairwise[case][a + b] = model["minimum"]
    require(runs["three"]["network"]["minimum"] == 3)
    require(runs["calibration"]["network"]["status"] == "INCOMPATIBLE")
    require(
        [v["example"]["scales"]["x"] for v in runs["calibration"]["forecasts"].values()]
        == ["2", "1"]
    )
    return {
        "pairwise_minimum": pairwise,
        "vertices": n,
        "link": list(map(str, r)),
        "fixed_clock": list(map(str, e)),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    runs = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        runs[name] = run.report
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        source = run.certificate()
        require(exchange.replay(path).certificate() == source)
        if args.verify:
            verify(source, theorem=THEOREM)
        write_file(args.output / f"{name}.lean", source)
        print(name, run.report["network"]["status"], flush=True)
    write_file(args.output / "controls.json", encode(controls(runs)))
    if args.verify:
        verify((EXAMPLES / "Reciprocity.lean").read_text(), theorem="Network.bounds", also=LEMMAS)
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
