"""Study 061. Two electronic calculations and a redundant raw measurement."""

import argparse
import hashlib
import json
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from .latent_inputs import LIGHT, LINES, data, verify_sources

# Counts et al. arXiv:2004.11383v3 Table I, column beta in kHz.
ID = "2004.11383v3"
SHA = "bf448b314f73754072d8aef642fefd2afffc67de22f81b3c9c409edfa68720be"
BETA = ["2212391.85", "2076421.58", "1609181.47", "1534144.06", "3685601.95"]
ERR = [37, 39, 22, 24, 33]  # units of 10 Hz
PAIRS = [(168, 170), (170, 172), (172, 174), (174, 176), (170, 174)]
# Ishiyama et al. arXiv:2505.04154v2 Table S7, m=1 eV, units of 1000 THz.
FACTORS = {
    "TW": LIGHT | {"nm436": "46.749"},
    "S39": {
        "mass": "0",
        "nm578": "-39.49",
        "nm467": "-295.06",
        "nm436": "49.74",
        "nm431": "-194.34",
        "nm411": "43.370",
    },
}
TARGETS = ("nm431", "nm467")


def verify(folder):
    verify_sources(folder)
    pdf = folder / (ID + ".pdf")
    if hashlib.sha256(pdf.read_bytes()).hexdigest() != SHA:
        raise ValueError(ID)

    def lines(pdf, n):
        text = subprocess.check_output(
            ["pdftotext", "-layout", "-f", str(n), "-l", str(n), str(pdf), "-"]
        )
        return ["".join(s.split()).replace("−", "-") for s in text.decode().splitlines()]

    for (a, b), v, e in zip(PAIRS, BETA, ERR, strict=True):
        if not any(s.startswith(f"({a},{b})") and f"{v}({e})" in s for s in lines(pdf, 3)):
            raise ValueError(v)
    table = lines(folder / "2505.04154v2.pdf", 31)
    order = ("nm578", "nm467", "nm436", "nm431", "nm411")
    if not any("578467436431411361" in s for s in table):
        raise ValueError("Порядок столбцов таблицы S7")
    for label, d in FACTORS.items():
        row = ("TW" if label == "TW" else "[S39]") + "".join(d[k] for k in order)
        if not any(row in s for s in table):
            raise ValueError(label)
    print("CAMPAIGN_SOURCES_CHECKED")


def ytterbium(scale="1.2", *, closure=True, theory="0"):
    p = data(4)
    values = [[str(1000 * Q(v)), str(10 * e * Q(scale))] for v, e in zip(BETA, ERR, strict=True)]
    p["rows"]["nm436"] = ["identity", values[:4]]
    effects = {
        k: {r: [v, str(abs(Q(v)) * Q(theory))] if Q(theory) else v for r, v in d.items()}
        for k, d in FACTORS.items()
    }
    p.update(terms=1, effects=effects)
    probes = {}
    for k in TARGETS:
        _, err = p["rows"][k][1][0]
        p["rows"][k][1][0] = "?"
        probes[k] = {"weights": {k: "1"}, "error": err}
    out = {"budget": 2, "probes": probes, "denominator": 20, "latent": p}
    if closure:
        out["checks"] = {"nm436": [[["0", "1", "1", "0"], values[4]]]}
    return out


def readings(keys=TARGETS):
    return {"readings": {k: LINES[k][1][0] for k in keys}}


def triangle():
    return {
        "axes": ["x", "y"],
        "budget": 2,
        "clouds": {
            "vertical": [["0", "0"], ["0", "3"]],
            "horizontal": [["0", "0"], ["3", "0"]],
            "diagonal": [["3", "0"], ["0", "3"]],
        },
        "probes": {k: {"weights": {k: "1"}, "error": "1/2"} for k in ("x", "y")},
    }


def inputs():
    return {
        "control": {
            "budget": 3,
            "probes": {
                "coarse": {"weights": {"s5": "1"}, "error": "7"},
                "fine": {"weights": {"s5": "1"}, "error": "1/100", "cost": 2},
            },
        },
        "coarse": {"readings": {"coarse": "27"}},
        "fine": {"readings": {"fine": "33"}},
        "triangle": triangle(),
        "adjacent": ytterbium("1", closure=False),
        "conflict": ytterbium("1"),
        "joint": ytterbium(),
        "wide": ytterbium("1.28"),
        "open": readings(),
    }


def write(folder, factory=inputs):
    def dump(spec, path=""):
        lines, groups = [], []
        for k, v in spec.items():
            if isinstance(v, dict):
                key = path + "." + k if path else k
                groups.append(f"[{key}]\n" + dump(v, key))
            else:
                lines.append(f"{k} = " + json.dumps(v))
        return "\n\n".join(part for part in ["\n".join(lines), *groups] if part)

    for name, spec in factory().items():
        (folder / (name + ".toml")).write_text(dump(spec) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pdf", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.write:
        write(args.write)
    if args.pdf:
        verify(args.pdf)
