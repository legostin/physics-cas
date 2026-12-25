"""Inputs for study 065. The same isotope law for the sources and the test masses."""

import argparse
import html
import re
from fractions import Fraction as Q
from pathlib import Path

from .calibrate_inputs import isotope, materials, mix, physics, subset
from .campaign_inputs import write
from .coherence_inputs import CHANNELS, physical

MAIN = {
    "H": (1, 1, "1.00782503223"),
    "He": (2, 4, "4.00260325413"),
    "O": (8, 16, "15.99491461957"),
    "Si": (14, 28, "27.97692653465"),
    "Mg": (12, 24, "23.985041697"),
    "Fe": (26, 56, "55.93493633"),
}


def verify(folder):
    for key, (z, a, m) in MAIN.items():
        raw = (folder / (key + ".html")).read_text()
        rows = []
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", raw, re.DOTALL | re.IGNORECASE):
            cells = [
                "".join(html.unescape(re.sub("<[^>]+>", "", c)).split()).split("(")[0]
                for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, re.DOTALL | re.IGNORECASE)
            ]
            rows.append(cells)
        if not any(v[:2] == [str(z), key] for v in rows) or not any(
            [str(a), m] == v[i : i + 2] for v in rows for i in range(len(v))
        ):
            raise ValueError(key)
    print("SOURCE_ISOTOPES_CHECKED")


def sources(width="0.1"):
    atoms = {key: isotope(z, a, m, False) for key, (z, a, m) in MAIN.items()}
    quartz = mix([(Q(MAIN[k][2]) * n, atoms[k]) for k, n in [("Si", 1), ("O", 2)]])
    bodies = {
        "Sun": mix([(74, atoms["H"]), (25, atoms["He"])]),
        "Earth": mix([(45, quartz), (32, atoms["Fe"]), (14, atoms["Mg"])]),
    }
    return {
        k: {
            "charge": {j: str(row[j]) for j in CHANNELS},
            "effect": {"nuclear": str(Q(width) * row["term"])},
        }
        for k, row in bodies.items()
    }


def options(width="0.1"):
    sample = physical(4)
    data = materials()
    earth = {}
    effects = {}
    for key in ("ti_pt", "be_ti"):
        item = sample["observations"][key]
        a, b = item["pair"]
        row = {k: 1000 * (data[a][k] - data[b][k]) for k in data[a]}
        earth[key] = {
            "source": "Earth",
            "band": item["band"],
            "response": {k: str(row[k]) for k in CHANNELS},
        }
        effects[key] = str(Q(width) * row["term"])
    return {
        "sources": sources(width),
        "observations": earth,
        "effects": {"nuclear": effects},
        "seed": {
            "action": {"kinetic": "2", "gauge": "1"},
            "constants": {"q": "1+11*phi/10^6", "electron": "1", "delta": "1"},
            "mass": "1-phi/10^6",
            "calibration": {"nuclear": "0"},
            "steps": ["-1", "1"],
        },
    }


def laboratory(cfg):
    # A hypothetical third attractor made of Be. Exact simulation only.
    be = materials()["Be"]
    pair = cfg["observations"]["be_ti"]
    third = {
        "charge": {k: str(be[k]) for k in CHANNELS},
        "effect": {"nuclear": str(be["term"] / 10)},
    }
    trial = {"labTi": {"source": "Lab", "response": pair["response"], "error": "210"}}
    return {
        **cfg,
        "sources": cfg["sources"] | {"Lab": third},
        "probes": trial,
        "effects": {
            "nuclear": cfg["effects"]["nuclear"] | {"labTi": cfg["effects"]["nuclear"]["be_ti"]}
        },
        "budget": 3,
    }


def simulate(pair, cfg):
    rows = (
        pair["table"]["observations"]
        | pair["table"]["probes"]
        | cfg["observations"]
        | cfg.get("probes", {})
    )

    def linear(row):
        return 11 * Q(row["q"]) + 3 * Q(row["alpha"])

    beta = {k: linear(v["charge"]) - 1 for k, v in cfg["sources"].items()}
    return {
        "exact": {k: str(beta[r["source"]] * linear(r["response"])) for k, r in rows.items()}
    }, str(-3 * beta["Sun"])


def inputs():
    table, mode = physics()
    cfg = options()
    altered = options()
    charge = altered["sources"]["Sun"]["charge"]
    charge["alpha"] = str(Q(charge["alpha"]) + Q(1, 10**6))
    pair = subset(table, mode, ["Al_PtRh", "Ti_TA6V"])
    proposed = {
        "remote": {"source": "Earth", "clock": {"alpha": "1"}, "error": "210"},
        "mixed": {"source": "Sun", "response": {"q": "1", "alpha": "1"}, "error": "210"},
    }
    changed = {k: v for k, v in altered.items() if k != "seed"}
    lab = laboratory(changed)
    ordinary = laboratory({k: v for k, v in cfg.items() if k != "seed"})
    three, y = simulate(pair, lab)
    no_lab = {k: v for k, v in ordinary.items() if k != "probes"}
    fine = laboratory(changed)
    fine["probes"]["labTi"]["error"] = "0.000001"
    return {
        "sources": cfg,
        "altered": changed,
        "pair": pair,
        "third": lab,
        "fine": fine,
        "ordinary": ordinary,
        "normal2": simulate(pair, no_lab)[0],
        "exact2": simulate(pair, changed)[0],
        "exact3": three,
        "control3": simulate(pair, ordinary)[0],
        "reveal": {"tested": {"optical": [y, y]}},
        "wrong": {"tested": {"optical": ["0", "0"]}},
        "choices": cfg | {"probes": proposed, "budget": 3},
        "read": {"readings": {"remote": ["-210", "210"]}},
        "toy": {
            "variables": ["x", "y", "t"],
            "observations": {"one": "x", "two": "y+x*t"},
            "targets": {"wanted": "y"},
            "probes": {"repeated": "x*(y+x*t)", "aux": "t"},
            "budget": 1,
        },
        "open": {"add": ["aux"]},
        "spin": {
            "variables": ["x", "y", "z"],
            "observations": {"r": "x^2+y^2+z^2"},
            "targets": {"component": "x"},
            "probes": {"plane": "y", "height": "z"},
            "budget": 2,
        },
        "chain": {
            "variables": ["x", "y", "t"],
            "observations": {"a": "x-t", "b": "2*y-x^2", "c": "(x-t)^2"},
            "targets": {"position": "y"},
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.sources:
        verify(args.sources)
    if args.write:
        args.write.mkdir(exist_ok=True, parents=True)
        write(args.write, inputs)
