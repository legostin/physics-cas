"""Unaltered 089 candidates, shifted orientations, null and resolution controls."""

import tomllib
from fractions import Fraction as Q

from physics_cas.casimir_profiles import active, cyclic, ring
from physics_cas.shield_fourier import Group

from .evolve_inputs import request
from .inputs_toml import write
from .torus_inputs import ROOT
from .torus_inputs import exports as targets
from .torus_inputs import recipe as prior

OUT = ROOT / "reports/casimir"
EX = ROOT / "examples/casimir"
FLOW = ROOT / "examples/workflow/casimir.toml"


def setup(blocks, cut=96, depth=5):
    return {
        "blocks": [b.record() for b in blocks],
        "scale_sq": "1/40000",
        "cut": cut,
        "depth": depth,
        "domain": "range",
    }


def demo():
    return setup([active(Group(10, 1, 4)), cyclic(10, 5, 2, 1, 2)])


def controls():
    # In "late", translations of [10,1,4] permute both rings of lengths 20 and 15.
    # The active radii still contribute even when the extra radii enter late.
    return {
        "demoLoop": (demo(), "maximum"),
        "twoRings": (setup([ring(0, 4, 1, 0), ring(0, 4, 1, 1)]), "minimum"),
        "late": (
            setup([active(Group(10, 1, 4)), ring(10, 20, 1, 0), ring(10, 15, 1, 1)]),
            "saddle",
        ),
    }


def scenario(g, count=1):
    d = [-7, -5] if g[0] == 10 else [5, 7]
    return {
        "domain": "range",
        "cut": 96,
        "depth": 5,
        "phases": "all",
        "sector": {"scheme": g, "coupling": d, "ratio": 1, "count": count},
    }


def edge(key):
    t = request(key)["sector"]
    s = scenario(t["scheme"])
    s.update(phases="fixed", domain="point", cut=192)
    s["sector"]["coupling"] = [t["D"]] * 2
    return s


def exports():
    entries = {"all" + k: (k, scenario(z["scheme"]), "excluded") for k, (_, z) in targets().items()}
    g = [10, 1, 4]
    return entries | {
        "tenMore": ("first", scenario(g) | {"phases": "fixed"}, "saddle"),
        "pointBase": ("base", edge("base"), "maximum"),
        "pointHigh": ("heavy", edge("high"), "maximum"),
    }


def updates():
    h = request("base")["sector"]["height_ev"]
    g = request("high")["sector"]["height_ev"]
    return {
        "gravity": ("allscan0", {"count": 152}, "excluded"),
        "negative": ("allscan0", {"count": -1}, "excluded"),
        "fixed": ("allscan0", {"phases": "fixed"}, "maximum"),
        "cancel": ("fixed", {"count": 0}, "passes"),
        "coarse": ("allscan0", {"depth": 0}, "unresolved"),
        "lowerBase": ("pointBase", {"ratio": str(Q(119, h))}, "passes"),
        "upperBase": ("pointBase", {"ratio": str(Q(121, h))}, "saddle"),
        "lowerHigh": ("pointHigh", {"ratio": str(Q(55, g))}, "passes"),
        "upperHigh": ("pointHigh", {"ratio": str(Q(56, g))}, "saddle"),
    }


def inputs():
    return {k: m for k, (m, _) in controls().items()} | {
        k: m for k, (_, m, _) in (exports() | updates()).items()
    }


def recipe():
    steps = []

    def add(k, op, src, status):
        h = f'[[steps]]\nname = "{k}"\n{op} = "{src}"\n'
        if op == "export":
            h += 'via = "casimir"\n'
        steps.append(h + f'file = "../casimir/{k}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    for k, (_, s) in controls().items():
        add(k, "run", "casimir", s)
    include = {src for src, _, _ in exports().values()}
    blocks = prior().split("[[steps]]")[1:]
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    for b in blocks:
        if tomllib.loads(b)["name"] in include:
            steps.append("[[steps]]" + b.rstrip() + "\n")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s)
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
