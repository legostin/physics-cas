"""Study 062. An independent edge, electronic features and a charged-particle control."""

import argparse
import hashlib
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from . import campaign_inputs

ID = "2111.01429v2"
SHA = "6c9f92151e2b2b7e7b7b3b45891b95ac5dcf348b4cd49bd7aa109fb903b4d9a5"
# Figueroa et al., Table I. Adjacent isotope pairs only. Units kHz.
GAMMA = ["1781785.36", "1672021.51", "1294454.44", "1233942.19"]
ERR = [71, 30, 24, 31]
X361 = "9.3176"


def verify(folder):
    campaign_inputs.verify(folder)
    pdf = folder / (ID + ".pdf")
    if hashlib.sha256(pdf.read_bytes()).hexdigest() != SHA:
        raise ValueError(ID)

    def page(source, n):
        s = subprocess.check_output(
            ["pdftotext", "-layout", "-f", str(n), "-l", str(n), str(source), "-"]
        )
        return "".join(s.decode().split()).replace("−", "-")

    text = page(pdf, 3)
    if "(kHz)" not in text:
        raise ValueError("Units")
    for k, (v, e) in enumerate(zip(GAMMA, ERR, strict=True)):
        if f"{168 + 2 * k}-{170 + 2 * k}{v}({e})" not in text:
            raise ValueError(v)
    order = ("nm578", "nm467", "nm436", "nm431", "nm411")
    prefix = "TW" + "".join(campaign_inputs.FACTORS["TW"][k] for k in order)
    if prefix + X361 not in page(folder / "2505.04154v2.pdf", 31):
        raise ValueError("X361")
    print("REVISE_SOURCES_CHECKED")


def options():
    nodes = {
        "o": (0, 0, 0, 0),
        "i": (1, 0, 0, 0),
        "id": (0, 0, 1, 0),
        "ifh": (2, 0, 0, 1),
        "n": (2, 0, 0, 0),
        "nfh": (2, 0, 1, 1),
        "np": (1, 1, 0, 0),
        "nd": (1, 0, 1, 0),
    }
    return {
        "features": ["s", "p", "d", "h"],
        "states": {k: list(map(str, v)) for k, v in nodes.items()},
        "degree": 2,
        "profile": ["-2"] * 4,
        "edges": {
            "mass": ["o", "o"],
            "nm411": ["i", "id"],
            "nm436": ["i", "id"],
            "nm467": ["i", "ifh"],
            "nm431": ["n", "nfh"],
            "nm578": ["n", "np"],
        },
    }


def charged():
    """Known static energy N*gamma + a seen through two arbitrary background components."""
    states = {"origin": ["0", "0"]}
    rows, edges, response = {}, {}, {}
    r, s, v = (1, 2, 3), (2, -1, 1), (1, -1, 2)
    for j, (name, lapse, kinetic, electric) in enumerate(
        [
            ("darkA", 0, 0, 0),
            ("darkB", 0, 0, 0),
            ("field", 0, 0, 10),
            ("gA", -1, 0, 0),
            ("gB", -2, 0, 0),
            ("kA", 0, 2, 0),
            ("kB", 0, 4, 0),
            ("both", -1, 2, 0),
            ("probe", -3, 5, 2),
        ]
    ):
        ell, k, a = (Q(t, 10) for t in (lapse, kinetic, electric))
        base = ell + k + a
        actual = (1 + ell) * (1 + k) + a - 1
        p, b = [(1, 0), (0, 1)][j] if j < 2 else (j - 3, (-1) ** j)
        values = [str(p * x + b * y + actual * z) for x, y, z in zip(r, s, v, strict=True)]
        states[name] = [str(ell), str(k)]
        edge = ["origin", name]
        if name == "probe":
            test = {
                "name": name,
                "edge": edge,
                "row": ["identity", ["?", *values[1:]]],
                "responses": {"additive": str(base)},
            }
            reading = values[0]
        else:
            rows[name] = ["identity", values]
            edges[name] = edge
            response[name] = str(base)
    return {
        "gravity": {
            "features": ["ell", "k"],
            "states": states,
            "degree": 2,
            "edges": edges,
            "profile": list(map(str, v)),
            "table": {"axes": ["x", "y", "z"], "rows": rows, "effects": {"additive": response}},
        },
        "probe": {"forecast": test},
        "answer": {"reading": reading},
    }


def inputs():
    gamma = [[str(1000 * Q(v)), str(e * 10)] for v, e in zip(GAMMA, ERR, strict=True)]
    return charged() | {
        "options": options(),
        "predict": {
            "forecast": {
                "name": "nm361",
                "edge": ["n", "nd"],
                "responses": {"TW": X361},
                "row": ["identity", ["?", *gamma[1:]]],
            }
        },
        "test": {"reading": gamma[0]},
        "refit": {"refit": True, "frontier": {"terms": 4, "ceiling": "0.14"}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pdf", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.write:
        campaign_inputs.write(args.write, inputs)
    if args.pdf:
        verify(args.pdf)
