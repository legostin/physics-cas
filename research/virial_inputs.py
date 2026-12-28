"""Search over phases and continuous force coefficients, study 086."""

import tomllib
from fractions import Fraction as Q

from .anchor_controls import coefficients
from .budget_inputs import RESPONSE, UNIT
from .evolve_inputs import ROOT, request
from .evolve_inputs import recipe as earlier
from .inputs_toml import write
from .predict_inputs import load as previous

EX = ROOT / "examples/virial"
OUT = ROOT / "reports/virial"
FLOW = ROOT / "examples/workflow/virial.toml"
ENERGY = UNIT * RESPONSE / 100
# Trigger only. No future measurements are supplied. Subtract the affine
# function through the two measured outer values in each channel.
FUTURE = {
    "contrasts": [[-32, "1/2", 0, 1, "Sr"], [0, "1/2", "-16/5", -1, "Sr"], [32, "1/2", 0, 1, "Sr"]]
}
STRIP = ("0.000065", 200000000, "0.005")


def base(positive=False):
    return {
        "charges": [list(map(str, v)) for v in list(coefficients())[::4]],
        "D": [5, 7] if positive else [-7, -5],
        "exposure": "same",
        "data": previous("order_base")["source"]["data"],
    }


def quadratic(positive=False, factor=1):
    return base(positive) | {
        "quadratic": {"response": str(RESPONSE), "energy": str(ENERGY * factor)}
    }


def sector(positive=False, span=STRIP):
    key = ("flip" if positive else "base") if isinstance(span, tuple) else span
    model = request(key)["sector"].copy()
    model.pop("D")
    high = model["scale"]
    if isinstance(span, tuple):
        model["scale"], model["height_ev"], high = span
    return base(positive) | {"sector": model, "upper": high}


def standalone():
    trial = base() | {
        "finite": {"modes": [[1, 1, 1], [1, -1, 2]], "radius_sq": 100000, "budget": "1/1250"},
        "response": str(RESPONSE),
    }
    return {
        "negative": quadratic(),
        "positive": quadratic(True),
        "raised": quadratic(factor=3),
        "demo": trial,
    }


def exports():
    a, b = sector(), sector(True)
    return {
        "strip": a,
        "mirror": b,
        "mean": a | {"exposure": "centroid"},
        "reverse": b | {"exposure": "centroid"},
        "wide": sector(span=("0.000037", 200000000, "0.005")),
        "weak": sector(span=("0.000035", 200000000, "0.005")),
        "light": sector(span="low"),
        "heavy": sector(span="high"),
        "limited": sector(span="high") | {"region": ["21/100", 201]},
        "future": a | {"data": FUTURE},
        "other": b | {"data": FUTURE},
    }


def readings():
    def null(w):
        return {"readings": [[i, str(-w), str(w)] for i in range(3)]}

    return {
        "tight": null(Q(1, 200)),
        "loose": null(Q(1, 100)),
        "signed": {"readings": [[0, 0, 0], [1, "1/50", "3/100"], [2, 0, 0]]},
    }


def inputs():
    return standalone() | exports() | readings()


def load(k):
    return tomllib.loads((EX / f"{k}.toml").read_text())


def recipe():
    steps = []

    def add(key, op, src, status):
        s = f'[[steps]]\nname = "{key}"\n{op} = "{src}"\n'
        if op == "export":
            s += 'via = "virial"\n'
        steps.append(s + f'file = "../virial/{key}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    for k in standalone():
        add(k, "run", "virial", "unresolved" if k == "raised" else "predicted")
    for block in earlier().split("[[steps]]")[1:]:
        if tomllib.loads(block)["name"] in ("seed", "srcfull", "srcother", "minus", "plus"):
            steps.append("[[steps]]" + block.rstrip() + "\n")
    for k, d in exports().items():
        add(
            k,
            "export",
            "plus" if d["D"][0] > 0 else "minus",
            "unresolved" if k in ("heavy", "weak") else "predicted",
        )
    for k in readings():
        add(k, "observe", "strip", "unresolved" if k == "loose" else "refuted")
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
