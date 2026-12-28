"""Study 084. Freeze the potentials, trial states and power in observable units."""

import tomllib
from fractions import Fraction as Q

from .anchor_inputs import day
from .budget_inputs import GRAVITY, RESPONSE, ROOT
from .inputs_toml import write
from .relay_inputs import load as previous

EX = ROOT / "examples/evolve"
OUT = ROOT / "reports/evolve"
FLOW = ROOT / "examples/workflow/evolve.toml"
INITIAL = {
    "reference": 58280,
    "offset": "536.9361426",
    "drift": "0.0209985097",
    "p": ["74.54903339", "-1182.86232207"],
    "q": ["0.000698979", "-0.207796776"],
}
# Height^(1/4) in eV, λ, second slow quadrature chosen to keep the initial
# velocity close to that of the base case. Other quadratures stay frozen.
BASE = (200000000, "0.00006706000233291661", INITIAL["p"][1])
TRIALS = {
    "base": BASE,
    "high": (20000000000, "0.000003112649591790568", "-25483.9960378396"),
    "low": (7000000, "0.0006267361232350166", "-126.5648581309"),
    "flip": BASE,
    "outside": (2000000, "0.001444761435837027", "-54.9037696119"),
    "up": (BASE[0], str(Q(BASE[1]) * Q("1.001")), BASE[2]),
    "down": (BASE[0], str(Q(BASE[1]) * Q("0.999")), BASE[2]),
    "near": (BASE[0], str(Q(BASE[1]) * Q("1.0001")), BASE[2]),
}
# These two have independent initial states. Do not interpret scale
# comparisons across them as varying just a single parameter.
REFIT = {
    "edge": (
        2700000,
        "0.001183298157584359",
        {
            "reference": 58280,
            "offset": "537.5984621",
            "drift": "0.0193975963",
            "p": ["78.20614693", "-17.4824203"],
            "q": ["0.019710995", "-0.200655595"],
        },
    ),
    "center": (
        2000000,
        "0.001443620698613632",
        {
            "reference": 58280,
            "offset": "535.4199344891",
            "drift": "0.027446723601",
            "p": ["66.1616292576", "4.2733623604"],
            "q": ["-0.007676777421", "-0.203328506297"],
        },
    ),
}

NAMES = [*TRIALS, *REFIT]
COMPARE = ["base", "high", "low", "flip", "edge", "near"]
PLAN = ["low", "base", "high"]
LABEL = "PTB Yb+ E3 / Sr, absolute 10^-18"


def request(key):
    if key in TRIALS:
        h, lam, v = TRIALS[key]
        initial = INITIAL | {"p": [INITIAL["p"][0], v]}
    else:
        h, lam, initial = REFIT[key]
    flip = key == "flip"
    sector = {
        "height_ev": h,
        "scale": lam,
        "G": str(GRAVITY),
        "response": str(RESPONSE),
        "D": 5 if flip else -5,
        "scheme": [5, 2, 2] if flip else [10, 1, 4],
    }
    return {"sector": sector, "horizon": 3600, "padding": "1/1000", "initial": initial}


def clocks(profile):
    old = previous("frozen")["profiles"][profile]
    return {
        "channels": {
            k: {"rows": v, "level": "free", "response": old[k], "gate": 2}
            for k, v in previous("standard")["observations"].items()
        }
    }


def calendar():
    first = day("2027-02-01")
    return {
        "first": str(first + Q(1, 2)),
        "days": day("2028-01-01") - first,
        "step": 90,
        "radius": "1/2",
        "families": {"light": ["low"], "large": ["base", "high"]},
    }


def local():
    model = {"modes": [[1, 0, 1], [0, 1, 4]], "budget": 6, "radius_sq": 1000000}
    demo = {
        "potential": {"finite": model},
        "initial": {"reference": 0, "p": [1, 0], "q": [0, 1]},
        "horizon": 4,
        "padding": "1/100",
    }
    return {
        "toy": demo,
        "coarse": demo | {"potential": {"finite": model | {"radius_sq": 1}}},
        "record": {
            "channels": {
                "readout": {
                    "rows": {"a": [0, 0, 0, 1], "b": ["1/4", "1/3", "1/2", 1]},
                    "level": "fixed",
                    "response": 1,
                    "gate": 1,
                }
            }
        },
    }


def inputs():
    return (
        local()
        | {k: request(k) for k in NAMES}
        | {"direct": clocks("mixPPP"), "reflected": clocks("mixPPN"), "calendar": calendar()}
    )


def load(k):
    return tomllib.loads((EX / f"{k}.toml").read_text())


def recipe():
    steps = []

    def add(key, op, src, path, status, via=""):
        head = (
            f'[[steps]]\nname = "{key}"\n{op} = '
            + (f'"{src}"' if isinstance(src, str) else str(src))
            + "\n"
        )
        if via:
            head += f'via = "{via}"\n'
        steps.append(head + f'file = "../{path}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("toy", "run", "evolve", "evolve/toy", "bounded")
    add("coarse", "run", "evolve", "evolve/coarse", "unresolved")
    add("example", "observe", "toy", "evolve/record", "compatible")
    add("seed", "run", "predict", "predict/order_base", "unresolved")
    for s, k, label in (("srcfull", "scan", "minus"), ("srcother", "flip", "plus")):
        add(s, "export", "seed", "vacuum/" + s, "cancelled", "shield")
        add(label, "export", s, "vacuum/" + k, "unresolved", "vacuum")
    for key in NAMES:
        add(
            key,
            "export",
            "plus" if key == "flip" else "minus",
            "evolve/" + key,
            "refuted" if key == "outside" else "bounded",
            "evolve",
        )
    for k in COMPARE:
        add(
            k + "Clocks",
            "observe",
            k,
            "evolve/" + ("reflected" if k == "flip" else "direct"),
            "compatible",
        )
    add("forecast", "join", PLAN, "evolve/calendar", "separated", "evolve")
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
