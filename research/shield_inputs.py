"""Study 082. Matter couplings, a previous clock turn and broken symmetries."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/shield"
OUT = ROOT / "reports/shield"
FLOW = ROOT / "examples/workflow/shield.toml"
PAIRS = [
    "two",
    "five",
    "eight",
    "thirteen",
    "eighteen",
    "twentyfive",
    "thirtytwo",
    "fortyone",
    "fifty",
    "sixtyone",
]
LOCAL = {"gravity": [1, 0, 1], "gauge": [0, 1, 0]}


def inputs():
    base = {"degree": 3, "profile": "mixPPP", "probe": {}}
    cases = {k: base | {"degree": i} for i, k in enumerate(PAIRS, 1)}
    tests = {
        "skew": base | {"scheme": [8, 1, 3]},
        "reverse": base | {"scheme": [8, 1, 5]},
        "fivecap": base | {"degree": 2, "probe": {"ratio": 40}},
        "skewcap": base | {"scheme": [8, 1, 3], "probe": {"ratio": 40}},
        "weak": base | {"degree": 2, "profile": "mixPNP"},
        "negative": base | {"profile": "mixPPN"},
        "last": base | {"profile": "mixPNN"},
        "twin": {"degree": 2, "profile": "mixPPP", "scheme": [2, 1, 1]},
        "under": {"degree": 3, "profile": "mixPPP", "budget": 7},
        "early": {"degree": 3, "profile": "mixPPP"},
    }
    raw = {
        "one": {"degree": 4, "hessians": {"field": [1, 0, 0]}},
        "simple": {"degree": 3, "hessians": LOCAL},
        "triple": {"degree": 3, "hessians": LOCAL | {"electron": [1, 0, 0]}},
        "trial": {"degree": 2, "hessians": LOCAL, "radius": 3},
        "extra": {"degree": 2, "hessians": LOCAL, "radius": 2, "modes": [[1, 0], [1, -1], [1, 2]]},
    }
    changes = {
        "unequal": {"weights": {"0": "1000001/1000000"}},
        "missing": {"weights": {"1": 0}},
        "phase": {"shifts": {"1": ["1/128", "1/2"]}},
        "common": {"common": "gravity"},
        "scaled": {"weights": {str(i): 2 for i in range(8)}},
    }
    return raw, cases | tests, {k: {"changes": v} for k, v in changes.items()}


def load(k):
    return tomllib.loads((EX / f"{k}.toml").read_text())


def recipe():
    raw, cases, changes = inputs()
    result = []

    def add(key, op, src, path, pred, via=""):
        head = f'[[steps]]\nname = "{key}"\n{op} = "{src}"\n'
        if via:
            head += f'via = "{via}"\n'
        if path:
            head += f'file = "../{path}.toml"\n'
        result.append(
            head + "[steps.expect]\n" + "".join(f'"{k}" = "{v}"\n' for k, v in pred.items())
        )

    add("seed", "run", "predict", "predict/order_base", {"status": "unresolved"})
    add("source", "run", "mixing", "predict/source", {"status": "unresolved"})
    add("geometry", "run", "mirror", "reciprocity/models", {"status": "forecast"})
    add("forces", "export", "geometry", "", {"status": "forecast"}, "reciprocity")
    for key in raw:
        add(key, "run", "shield", "shield/" + key, {"status": "cancelled"})
    for key in cases:
        z = {"status": {"twin": "exposed", "under": "insufficient"}.get(key, "cancelled")}
        if key in PAIRS or key in (
            "skew",
            "reverse",
            "weak",
            "negative",
            "last",
            "fivecap",
            "skewcap",
        ):
            z["clock.status"] = (
                "refuted" if key in (*PAIRS[::2], "negative", "last", "fivecap") else "unresolved"
            )
        source = {"early": "forces", "negative": "source"}.get(key, "seed")
        add(key, "export", source, "shield/" + key, z, "shield")
    for key in changes:
        add(
            key,
            "observe",
            "eight",
            "shield/" + key,
            {"status": "cancelled" if key == "scaled" else "exposed"},
        )
    return "\n".join(result)


if __name__ == "__main__":
    a, b, c = inputs()
    write(EX, a | b | c)
    FLOW.write_text(recipe())
