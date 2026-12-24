"""Reproduce study 063 and independently verify the projections and experimental designs."""

import argparse
import tomllib
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from physics_cas import coherence, coherence_lean, lab, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .coherence_inputs import PDF, ROOT, design, inputs, triangle

LEAN = ("disproved", "checked", "two", "menu", "small", "large", "four", "lift", "edges", "mock")
NAMES = (
    "triangle",
    "disproved",
    "sources",
    "galaxy",
    "checked",
    "two",
    "menu",
    "small",
    "large",
    "four",
    "lift",
    "edges",
    "mock",
)


def require(ok):
    if not ok:
        raise ArithmeticError("Не совпали независимые проверки опыта 063")


def solar_vertices(r):
    """Here every non-solar instrument accepts zero. Work in the solar coordinates only."""
    spec = r["input"]
    obs = {k: v for k, v in spec["observations"].items() if v["source"] == "Sun"}
    names = list(obs)
    a = sp.Matrix([[Q(x) for x in r["rows"][k]] for k in names])
    n = a.cols
    bands = [list(map(Q, obs[k]["band"])) for k in names]
    goals = sp.Matrix([list(map(Q, r["rows"][k])) for k in spec["targets"]])
    for item in spec["observations"].values():
        if item["source"] != "Sun":
            require(Q(item["band"][0]) <= 0 <= Q(item["band"][1]))
    values = []
    for subset in combinations(range(len(names)), n):
        square = a[list(subset), :]
        if square.det() == 0:
            continue
        inv = square.inv()
        for ends in product(*(bands[i] for i in subset)):
            v = inv * sp.Matrix(ends)
            if all(lo <= x <= hi for (lo, hi), x in zip(bands, a * v, strict=True)):
                values.append(goals.dot(v))
    pair = list(map(str, [min(values), max(values)]))
    forecast = next(iter(r["forecasts"].values()))
    require(forecast["ranges"] == [{"ends": pair, "closed": [True, True]}])
    return pair


def independent_menu(r):
    """Enumerate the exact 3x3 reconstruction formulas by Cramer's rule."""
    spec = r["input"]
    keys = [k for k, v in spec["observations"].items() if v["source"] == "Sun"]
    widths = {
        k: (Q(spec["observations"][k]["band"][1]) - Q(spec["observations"][k]["band"][0])) / 2
        for k in keys
    }
    widths.update({k: Q(v["error"]) for k, v in spec["probes"].items()})

    def row(k):
        return list(map(Q, r["rows"][k]))

    scores = []
    for plan in r["structure"]["plans"]:
        names = keys + plan["add"]
        best = None
        for indices in combinations(names, 3):
            a = sp.Matrix([row(k) for k in indices])
            den = a.det()
            if not den:
                continue
            radius = Q(0)
            for i, k in enumerate(indices):
                b = a.copy()
                b[i, :] = sp.Matrix([row("optical")])
                radius += abs(Q(b.det() / den)) * widths[k]
            best = radius if best is None else min(best, radius)
        require((None if best is None else str(best)) == plan["worst"])
        if best is not None:
            scores.append((best, plan["add"]))
    require(len(r["structure"]["plans"]) == 46)
    require(min(scores)[1] == r["structure"]["minimax"]["selected"]["add"])
    return [{"radius": str(v), "add": names} for v, names in sorted(scores)]


def controls(results):
    d = triangle()
    d["observations"]["Cz"] = d["targets"]["Cz"] | {"band": ["14", "14"]}
    d["targets"] = {"copy": d["targets"]["Cz"]}
    for source in ("A", "B", "C"):
        subset = {k: v for k, v in d["observations"].items() if v["source"] != source}
        require(coherence.study(d | {"observations": subset})["status"] == "forecast")
    require(coherence.study(d)["status"] == "incompatible")
    require(results["disproved"]["status"] == "refuted")
    for k in ("galaxy", "menu"):
        a = results[k]["forecasts"]["optical"]
        require(a["ranges"] == [{"ends": [None, None], "closed": [False, False]}])
    require(results["galaxy"]["forecasts"] == results["checked"]["forecasts"])
    require(
        results["large"]["forecasts"]["sunPt"]["ranges"]
        == results["four"]["forecasts"]["sunPt"]["ranges"]
    )
    require(results["lift"]["structure"]["blind_with_probes"] == [])
    study = results["edges"]["structure"]
    require(
        [study["plans"][i]["add"] for i in study["minimax"]["optimal"]] == [["fromHole"], ["fromP"]]
    )
    lo, hi = map(Q, results["mock"]["forecasts"]["delta361"]["ranges"][0]["ends"])
    require(hi - lo == Q("0.02"))
    variants = {}
    for width in ("50", "100", "210", "400", "940"):
        p = results["menu"] if width == "210" else coherence.study(design(width))
        variants[width] = p["structure"]["minimax"]["selected"]
    return {
        "source_sha256": PDF,
        "solar_vertices": {k: solar_vertices(results[k]) for k in ("two", "small", "large")},
        "finite_designs": independent_menu(results["menu"]),
        "sensitivity": variants,
    }


def generate(folder, lean):
    for k, v in inputs().items():
        require(tomllib.loads((ROOT / f"examples/coherence/{k}.toml").read_text()) == v)
    flow = workflow.run(ROOT / "examples/workflow/coherence.toml")
    lab.write_file(folder / "coherence.json", lab.encode(flow))
    results = flow["results"]
    for k in NAMES:
        lab.write_file(folder / (k + ".json"), lab.encode(results[k]))
    lab.write_file(folder / "controls.json", lab.encode(controls(results)))
    for name in LEAN:
        src = coherence_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=coherence_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
