"""Study 063. Two free-fall experiments, galactic contrasts, a clock and a structural control."""

import argparse
import hashlib
import subprocess
import tomllib
from itertools import combinations
from pathlib import Path

from .campaign_inputs import write

ROOT = Path(__file__).resolve().parents[1]
PDF = {
    "1207.2442v1": "f24146895b758afd8749d38d33be1fb6943fa8e54a9934c609076cb5995aaf26",
    "2209.15487v1": "790aeec17229c93bd63618ae790a37d4452e7b0b4ea1c9f4e41128b0a88f78ef",
    "2602.02815v1": "3bbd4d70dc39b2b28ebd64fdbde7537c034fd9783bfec0252625b2d68480ca84",
    "2010.06620v2": "8ce87b84b6066dcf8969758395043b266332e4c82d21353c7a3a3e9be707314b",
    "2301.01186v1": "61a9b84a8895a3c15c6ecfde837a6edbf2c30992bdfb563262809674fa0a3011",
}
BODIES = ("Be", "Al", "Ti", "TA6V", "PtRh")
X = ["Be", "Ti"]
Y = ["Be", "Al"]
Z = ["TA6V", "PtRh"]
CHANNELS = ["q", "alpha", "electron", "delta"]
OPTICAL = ["-8000", "36000"]


def verify(folder):
    markers = {
        "1207.2442v1": (11, ["-2.1±3.1-1.2±2.6", "0.3±1.8-0.7±1.3", "-3.1±4.7-5.2±4.0"]),
        "2209.15487v1": (5, ["η(Ti,Pt)=[-1.5±2.3(stat)±1.5(syst)]×10-15"]),
        "2602.02815v1": (3, ["Be-Al≤2.1×10-13"]),
        "2010.06620v2": (4, ["14(11)×10-9"]),
        "2301.01186v1": (5, ["δm=1.7×10", "me=5.5×10", "Qe=8.2×10"]),
    }
    for name, sha in PDF.items():
        p = folder / (name + ".pdf")
        if hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise ValueError(name)
        n, checks = markers[name]
        raw = subprocess.check_output(
            ["pdftotext", "-layout", "-f", str(n), "-l", str(n), str(p), "-"]
        )
        text = "".join(raw.decode().split()).replace("−", "-")
        for key in checks:
            if key not in text:
                raise ValueError(key)
    print("COHERENCE_SOURCES_CHECKED")


def triangle():
    rows = {
        k: {"source": k[0], "response": {k[1]: "1"}} for k in ["Ax", "Ay", "By", "Bz", "Cx", "Cz"]
    }
    test = rows.pop("Cz")
    return {
        "channels": ["x", "y", "z"],
        "observations": {
            k: v | {"band": [str(i + 1)] * 2} for i, (k, v) in enumerate(rows.items())
        },
        "targets": {"Cz": test},
    }


def physical(dim=3):
    raw = tomllib.loads((ROOT / "examples/matter/alloys.toml").read_text())
    return {
        "channels": CHANNELS[:dim],
        "materials": {k: raw["materials"][k] for k in [*BODIES, "V", "Pt", "Rh"]},
        "observations": {k: raw["observations"][k] for k in ("be_ti", "be_al", "ti_pt")},
        "targets": {"optical": {"source": "Sun", "clock": {"alpha": "1"}}},
    }


def solar(dim=3):
    p = physical(dim)
    p["observations"]["sunTi"] = {"source": "Sun", "pair": X, "band": ["-1250", "630"]}
    return p


def design(error="210", budget=2):
    probes = {
        a + "_" + b: {"source": "Sun", "pair": [a, b], "error": error}
        for a, b in combinations(BODIES, 2)
        if [a, b] != Y
    }
    return solar() | {"probes": probes, "budget": budget}


def reverse(dim):
    p = solar(dim)
    p["observations"]["optical"] = p["targets"]["optical"] | {"band": OPTICAL}
    p["targets"] = {"sunPt": {"source": "Sun", "pair": Z}}
    return p


def inputs():
    return {
        "triangle": triangle(),
        "contradiction": {"tested": {"Cz": ["14", "14"]}},
        "sources": physical()
        | {
            "probes": {
                "gAl": {"source": "Galaxy", "pair": Y, "error": "5.2"},
                "gTi": {"source": "Galaxy", "pair": X, "error": "6.2"},
            }
        },
        "galaxy": {"readings": {"gAl": ["-6.4", "4"], "gTi": ["-8.3", "4.1"]}},
        "clock": {"tested": {"optical": OPTICAL}},
        "two": solar(2),
        "menu": design(),
        "small": reverse(2),
        "large": reverse(3),
        "four": reverse(4),
        "lift": reverse(4)
        | {
            "targets": {"e": {"source": "Sun", "response": {"electron": "1"}}},
            "probes": {
                "fall": {"source": "Sun", "pair": Z, "error": "210"},
                "independent": {
                    "source": "Sun",
                    "response": {"electron": "1", "q": "1"},
                    "error": "1",
                },
            },
        },
        "edges": {
            "key": "TW",
            "budget": 1,
            "targets": {"delta361": ["n", "nd"]},
            "probes": {
                "fromP": [["np", "nd"], 1, "1/100"],
                "fromHole": [["nfh", "nd"], 1, "1/100"],
                "fromIon": [["i", "nd"], 1, "1/100"],
                "between": [["np", "nfh"], 1, "1/100"],
            },
        },
        "mock": {"readings": {"fromP": ["5", "5.02"]}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pdf", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.write:
        args.write.mkdir(exist_ok=True, parents=True)
        write(args.write, inputs)
    if args.pdf:
        verify(args.pdf)
