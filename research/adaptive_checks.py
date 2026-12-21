"""Study 014. Cross-check adversaries against the original bands and walk the policies."""

import argparse
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

from physics_cas import adaptive, measure
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.measure_lean import THEOREM
from research.families_checks import DISTANCES, POWERS, polygon, strip, threshold
from research.measure_checks import require

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def sample(name):
    return measure.load(EXAMPLES / "adaptive" / f"{name}.toml")


def scaled(d, n):
    return d | {
        "probes": {
            k: (v if k in d.get("observed", {}) else v | {"error": str(F(v["error"]) * n)})
            for k, v in d["probes"].items()
        }
    }


def powers(r):
    if "variants" not in r:
        return POWERS
    return {k: info["integers"]["n"] for k, info in r["variants"].items()}


def check_history(run, readings, fits, factor, cap):
    r = run.report
    require(len(fits) == 2, "two distinct fits")
    for k, point in fits.items():
        n = powers(r)[k]
        a, b = map(F, point["values"])
        require(0 <= a <= cap and 0 <= b <= cap, (a, b))
        for row in DISTANCES.values():
            x, lo, hi = strip(row, 2)
            require(lo <= a * x**3 + b * x**n <= hi, k)
        for key, y in readings.items():
            p = run.probes[key]
            x = 1 + F(p.at)
            require(abs(a * x**3 + b * x**n - F(y)) <= F(p.error) * factor, (k, key))


def sky_controls(run, cap):
    r = run.report
    labels = powers(r)
    polys = {k: polygon(n, cap=cap) for k, n in labels.items()}
    require(sorted(k for k, v in polys.items() if v) == r["survivors"], "generated support")
    menu = run.probes.keys() - run.observed.keys()
    p = r["two_step"]
    lo, hi = p["lower"], p["upper"]
    require(lo["fixed"] == hi["fixed"] and lo["adaptive"] == hi["adaptive"], "sharp")
    # The fixed-pair calculation uses independent clipping and separating axes.
    for i, j in combinations(sorted(menu), 2):
        xs = [1 + F(run.probes[k].at) for k in (i, j)]
        tol = tuple(F(run.probes[k].error) for k in (i, j))
        images = [
            [tuple(a * x**3 + b * x ** labels[k] for x in xs) for a, b in polys[k]]
            for k in r["survivors"]
        ]
        expected = min(threshold(a, b, tol) for a, b in combinations(images, 2))
        require(expected == F(lo["fixed"][i + " " + j]), (i, j))
    # A *single* first value must work against every second probe.
    count = 0
    require(hi["obstructions"].keys() == menu, "all first probes")
    for i, tree in hi["obstructions"].items():
        factor = F(hi["adaptive"][i]["scale"])
        require(tree["answers"].keys() == menu - {i}, "all second probes")
        for j, node in tree["answers"].items():
            check_history(run, {i: tree["value"], j: node["value"]}, node["fits"], factor, cap)
            count += 1
    for pair, tree in hi["fixed_obstructions"].items():
        i, j = pair.split()
        node = tree["answers"][j]
        check_history(
            run, {i: tree["value"], j: node["value"]}, node["fits"], F(hi["fixed"][pair]), cap
        )
    fixed = max(map(F, lo["fixed"].values()))
    limit, first = max((F(rec["scale"]), k) for k, rec in lo["adaptive"].items())
    require(fixed < F(1, 2) < limit < 1 and first == "z35", "critical interval")
    return {
        "fixed": str(fixed),
        "adaptive": str(limit),
        "relative_gain": str(limit / fixed - 1),
        "first": first,
        "switch": lo["adaptive"][first]["switch"],
        "branches_checked": count,
        "surviving_powers": sorted(labels[k] for k in r["survivors"]),
    }


def readouts(run):
    """Simulate rounded readings from a point inside each polygon using no strategy oracle."""
    r = run.report
    cases = {}
    for k in r["survivors"]:
        n = powers(r)[k]
        vertices = polygon(n)
        a, b = (sum(v) / len(v) for v in zip(*vertices, strict=True))
        path = []
        while True:
            step = adaptive.follow(run, path)
            if not step["next"]:
                require(step["status"] == "IDENTIFIED" and step["survivors"] == [k], k)
                break
            key = step["next"]
            p = run.probes[key]
            x = 1 + F(p.at)
            f = a * x**3 + b * x**n
            reading = F(round(f * 1000), 1000)
            require(abs(f - reading) <= F(p.error), key)
            path.append(f"{key}={reading}")
            require(len(path) <= 2, "extra probe")
        cases[k] = path
    return cases


def forks(run):
    """Exercise every branch with genuinely ambiguous first readings."""
    cases = {}
    strategy = run.report["two_step"]["lower"]["adaptive"]["z35"]["switch"]
    for y in range(17, 17 + len(strategy)):
        first = [f"z35={y}"]
        step = adaptive.follow(run, first)
        key = step["next"]
        require(key == strategy[y - 17]["probe"], "wrong probe")
        z = 1 + F(run.probes[key].at)
        results = {}
        for k in step["survivors"]:
            n = powers(run.report)[k]
            points = polygon(n)

            def value(pt, exponent=n):
                return pt[0] * F(135, 100) ** 3 + pt[1] * F(135, 100) ** exponent

            low, high = min(points, key=value), max(points, key=value)
            truth = max(value(low), min(F(y), value(high)))
            require(abs(truth - y) <= F(run.probes["z35"].error), (k, y))
            w = (truth - value(low)) / (value(high) - value(low))
            a, b = (i + (j - i) * w for i, j in zip(low, high, strict=True))
            reading = F(round((a * z**3 + b * z**n) * 1000), 1000)
            path = [*first, f"{key}={reading}"]
            require(adaptive.follow(run, path)["survivors"] == [k], path)
            results[k] = path
        require(len(results) >= 2, (key, y))
        cases[str(y)] = results
    return cases


def study(out, verify_lean):
    def case(key, d, proof=False):
        run = measure.experiment(d)
        r = run.report
        a = r["adaptive"]
        require(r["optimal_cost"] and a["optimal_cost"], key)
        print(key, r["plan"]["cost"], a["cost"], flush=True)
        write_file(out / f"{key}.json", encode(r))
        if proof:
            source = run.certificate()
            if verify_lean:
                verify(source, theorem=THEOREM)
                print("LEAN_VERIFIED", key, flush=True)
            write_file(out / f"{key}.lean", source)
        return run

    controls = {}
    for key in ("sky", "spectrum"):
        run = case(key, sample(key), True)
        require(run.report["plan"]["cost"] == run.report["adaptive"]["cost"] == 3, key)
        controls[key] = sky_controls(run, 40)
        half = case(key + "_half", scaled(sample(key), F(1, 2)))
        require(half.report["plan"]["cost"] == 3 and half.report["adaptive"]["cost"] == 2, key)
        controls[key]["simulated"] = readouts(half)
        controls[key]["forks"] = forks(half)
        reduced = half.report["two_step"]["lower"]["adaptive"]
        require(F(reduced["z35"]["scale"]) == 2 * F(controls[key]["adaptive"]), "scaled")
    more = sample("spectrum")
    more["models"]["history"]["bounds"] = {k: ["0", "400"] for k in ("a", "b")}
    controls["wider_box"] = sky_controls(measure.experiment(more), 400)
    for k in ("fixed", "adaptive", "switch"):
        require(controls["wider_box"][k] == controls["spectrum"][k], k)

    d = measure.load(EXAMPLES / "families/couplings.toml")
    d["families"].update(adaptive=True, two_step=True)
    field = case("couplings", d)
    require(field.report["adaptive"]["cost"] == 2, "fields")
    p = field.report["two_step"]
    bounds = []
    for key in ("lower", "upper"):
        pair = max(map(F, p[key]["fixed"].values()))
        require(pair == max(F(v["scale"]) for v in p[key]["adaptive"].values()), key)
        bounds.append(str(pair))
    controls["fields"] = bounds

    tree = case("tree", sample("tree"))
    require(tree.report["plan"]["cost"] == 7 and tree.report["adaptive"]["cost"] == 3, "tree")
    # The same bias is used along a path. Test both endpoints of every error.
    count = 0
    for name, variant in tree.report["variants"].items():
        bits = variant["integers"]
        r, s, b = (bits[k] for k in ("r", "s", "b"))
        for bias, *noise in product((-1, 1), repeat=4):
            path = []
            for k, bit in enumerate((r, s, b)):
                step = adaptive.follow(tree, path)
                require(step["next"] is not None, "too early")
                path.append(step["next"] + "=" + str(bit + F(bias + noise[k], 10)))
            require(adaptive.follow(tree, path)["survivors"] == [name], path)
            count += 1
    controls["tree_paths"] = count
    write_file(out / "controls.json", encode(controls))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    study(args.directory, args.verify)
