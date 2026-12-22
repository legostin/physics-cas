"""Compile the full conformal model for study 028 from the prior reading bands."""

import json
import tomllib
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def pion():
    base = tomllib.loads((ROOT / "examples/relations/conformal.toml").read_text())["relations"]
    rows = [r for r in base["readings"] if r[0] == "F"]
    rows.extend(
        r + [c] for r, c in zip(base["replications"]["both"], ["0.632", "0.473"], strict=True)
    )
    profiles = [list(map(str, coeff)) for coeff in product((705, 759), (-1037, -925), (-840, -442))]
    return {
        "cut": "4*(169/1000)^2",
        "span": "4",
        "extent": "2",
        "extend": "4",
        "steps": 16,
        "denominator": 4,
        "averages": 3,
        "depth": 2,
        "profiles": profiles,
        "readings": rows,
    }


def source():
    out = ["# Study 028. Regenerate with python -m research.continuation_inputs.", "[continuation]"]
    for k, v in pion().items():
        if isinstance(v, list):
            out.extend([k + " = [", *("  " + json.dumps(r) + "," for r in v), "]"])
        else:
            out.append(k + " = " + json.dumps(v))
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    (ROOT / "examples/continuation/pion.toml").write_text(source())
