"""Match the catalogue, then compare orbits of the repeated parameter sets."""

import tomllib

from . import pendulum_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/twins"
OUT = ROOT / "reports/twins"
FLOW = ROOT / "examples/workflow/twins.toml"


def demo():
    return {
        "scheme": [10, 1, 4],
        "scale": "1/200",
        "extra": 10,
        "winding": 2,
        "depth": 4,
        "cut": 192,
    }


def other(m, n=20, depth=4):
    return {"dimension": n, "sides": m, "delta": "0.00224", "cut": 192, "depth": depth}


def cases():
    return {
        "demo": (demo(), "resolved"),
        "three": (other(3, 6, 2), "signed"),
        "five": (other(5), "signed"),
        "seven": (other(7), "signed"),
        "nine": (other(9), "signed"),
        "eleven": (other(11, 20, 5), "signed"),
        "thirteen": (other(13, 20, 5), "signed"),
        "fifteen": (other(15, 20, 5), "signed"),
    }


def exports():
    q = {"days": "full", "cut": 192, "depth": 4}
    return {
        "late": ("alldualA", q, "bounded"),
        "early": ("earlydualA", q, "bounded"),
        "reverse": ("alldualB", q, "bounded"),
        "alone": ("allsingle", q, "open"),
    }


def updates():
    return {
        "unfiltered": ("eleven", {"extreme": False}, "open"),
        "scan1": ("demo", {"scheme": [10, 1, 6]}, "resolved"),
        "flip0": ("demo", {"scheme": [5, 2, 2]}, "resolved"),
        "flip1": ("demo", {"scheme": [5, 2, 3]}, "resolved"),
        "fewer": ("demo", {"extra": 9}, "unique"),
        "slow": ("demo", {"winding": 1}, "unique"),
        "loose": ("demo", {"depth": 0}, "open"),
        "short": ("late", {"days": 60}, "bounded"),
        "large": ("five", {"delta": "1/20"}, "open"),
        "first": ("demo", {"depth": 2}, "resolved"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {
        k: t for k, (_, t, _) in (exports() | updates()).items()
    }


def recipe():
    blocks = pendulum_inputs.recipe().split("[[steps]]")[1:]
    include = {u for u, _, _ in exports().values()}
    include.add("earlydualB")
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../twins/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    for k, (_, s) in cases().items():
        add(k, "run", "twins", s)
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "twins")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
