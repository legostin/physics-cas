"""One-sided time tests and controls for the origin of the optical trend."""

import tomllib

from . import exposure_inputs
from .budget_inputs import ROOT
from .inputs_toml import write
from .pendulum_inputs import NAMES, request

EX = ROOT / "examples/drift"
OUT = ROOT / "reports/drift"
FLOW = ROOT / "examples/workflow/drift.toml"
WINDOWS = [
    ["-3629/10", "211/20", "237/10", -1, "Sr1"],
    ["-228/5", "9/20", "0", -1, "Sr1"],
    ["11/20", "1/10", "13019/1000", 1, "Sr1"],
    ["157/20", "1/5", "43/2", -1, "Sr1"],
    ["91/4", "1/5", "73/5", -1, "Sr1"],
    ["507/20", "3/10", "2071/250", -1, "Sr1"],
    ["393/5", "1/4", "6129/500", -1, "Sr1"],
    ["574/5", "1/4", "47", -1, "Sr1"],
    ["2727/20", "1/5", "323/10", -1, "Sr1"],
    ["647/4", "3/10", "2337/200", 1, "Sr1"],
    ["4553/20", "3/10", "5297/200", 1, "Sr1"],
    ["1164/5", "1/4", "28939/1000", 1, "Sr1"],
    ["3047/10", "3/20", "35837/1000", 1, "Sr1"],
    ["7691/20", "51/10", "139/10", 1, "Sr1"],
    ["9713/20", "1", "29/2", 1, "Sr1"],
    ["4193/2", "19/2", "16393/200", -1, "Sr4"],
    ["4193/2", "19/2", "9893/200", 1, "Sr4"],
    ["4613/2", "15/2", "16033/200", -1, "Sr4"],
    ["4613/2", "15/2", "9053/200", 1, "Sr4"],
    ["2443", "4", "16453/200", -1, "Sr4"],
    ["2443", "4", "10913/200", 1, "Sr4"],
    ["2700", "61", "15863/200", -1, "Srnew"],
    ["2700", "61", "3663/200", 1, "Srnew"],
]
LABELS = [
    "r000",
    "r009",
    "r011",
    "r022",
    "r031",
    "r033",
    "r035",
    "r044",
    "r061",
    "r062",
    "r075",
    "r078",
    "r080",
    "r086",
    "r092",
    "C1",
    "C1",
    "C2",
    "C2",
    "C3",
    "C3",
    "laserTwo",
    "laserTwo",
]
PRIOR = {"r009", "r011", "r033", "r035", "r062", "r075", "r078", "r080"}


def demo():
    return {
        "windows": [[0, 0, 1, -1, "a"], [0, 0, 1, 1, "a"], [1, 0, 3, -1, "a"], [1, 0, 3, 1, "a"]],
        "sampling": "every",
        "spread": 0,
        "anchors": [0],
        "step": 1,
        "limit": 128,
        "baseline": [1, 3],
        "oscillators": [{"period": ["0.999", "1.001"], "amplitude": 10, "residual": "0.01"}],
    }


def probe():
    return {
        "windows": WINDOWS,
        "sampling": "every",
        "spread": 0,
        "anchors": [35, 2170],
        "step": 10,
        "limit": 1000,
        "baseline": ["0.01", "0.03"],
        "split": ["20.4", 38],
        "momentum_ev": request("102", "single")["momentum_ev"],
        "multiplicity": "graviton",
        "picks": [request("102", k)["pick"] for k in NAMES],
    }


def exports():
    return {"allFive": ("heavy", probe(), "bounded")}


def updates():
    return {
        "unresolved": ("demo", {"baseline": [2, 3]}, "open"),
        "box": (
            "demo",
            {"oscillators": [{"period": [1, 2], "amplitude": "0.1", "residual": 1}]},
            "bounded",
        ),
        "few": ("allFive", {"limit": 2}, "open"),
        "calibrated": ("allFive", {"spread": 10, "baseline": ["0.001", "0.08"]}, "bounded"),
        "large": ("allFive", {"spread": 40}, "open"),
        "without": (
            "allFive",
            {"windows": [w for w, k in zip(WINDOWS, LABELS, strict=True) if k != "r011"]},
            "open",
        ),
        "centers": ("allFive", {"windows": [[t, 0, y, s, g] for t, _, y, s, g in WINDOWS]}, "open"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = exposure_inputs.recipe().split("[[steps]]")[1:]
    include = {"heavy"}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../drift/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "drift", "bounded")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "drift")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
