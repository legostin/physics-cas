"""Sharp coefficient, anisotropic terms, and a direct link to the valley catalogue."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/escape"
OUT = ROOT / "reports/escape"
FLOW = ROOT / "examples/workflow/escape.toml"


def cap(n=20, price="201/100", cut=192, p=None):
    return {
        "mode": "threshold",
        "n": n,
        "power": p or n + 4,
        "rate": p or n + 4,
        "cut": cut,
        "price": price,
    }


def flux(n, k, v=2):
    return {"mode": "flux", "n": n, "size": k, "strength": v, "power": n + 4}


def pairs(connected=False):
    return [
        [7 * ((k == i) - (k == j)) for k in range(4)]
        for i in range(4)
        for j in range(4)
        if i != j and (connected or i // 2 == j // 2)
    ]


def exponential(w, a):
    return {
        "mode": "powers",
        "powers": w,
        "prices": [a] * len(w),
        "power": len(w[0]) + 4,
        "cut": 192,
    }


def diagonal(q):
    return [[int(i == j) * q for i in range(4)] for j in range(4)]


def cases():
    return {
        "demo": (cap(), "minimum"),
        "nineteen": (cap(19), "escape"),
        "small": (cap(2, "407/200"), "minimum"),
        "long": (cap(4, "7/2", 192, 5), "open"),
        "high": (cap(36, "201/100"), "minimum"),
        "axis": (cap(4, "2.1"), "escape"),
        "group": (exponential(pairs(), 1), "escape"),
        "balanced": (exponential(diagonal(8), "2.32"), "bounded"),
        "corners": (
            exponential([[12, 1, 2, 3], [2, 14, 3, 1], [2, 5, 17, 1], [1, 0, 3, 15]], 1),
            "escape",
        ),
        "twoform": (flux(20, 2), "escape"),
        "highest": (flux(20, 19), "escape"),
        "family": (flux(100, 50), "escape"),
    }


def exports():
    return {
        "critical": ("library", {"offset": 0, "price": "201/100", "cut": 192}, "mixed"),
        "bare": ("library", {"offset": 0, "price": 0, "cut": 192}, "escape"),
    }


def updates():
    return {
        "short": ("demo", {"cut": 20}, "open"),
        "strong": ("demo", {"rate": 25, "price": "1/1000000"}, "confined"),
        "weak": ("demo", {"rate": 23, "price": 1000000}, "escape"),
        "near": ("demo", {"price": "2.0099604"}, "open"),
        "deep": ("near", {"cut": 512}, "minimum"),
        "resolve": ("long", {"cut": 512}, "minimum"),
        "linked": ("group", {"powers": pairs(True), "prices": [1] * 12}, "confined"),
        "reweighted": (
            "corners",
            {"powers": [[14, 1, 2, 3], [2, 16, 3, 1], [2, 5, 19, 1], [1, 0, 3, 17]]},
            "confined",
        ),
        "insufficient": ("balanced", {"prices": [1, 3, 3, 3]}, "escape"),
        "asymmetric": ("balanced", {"prices": ["2.2", 4, 4, 4]}, "open"),
        "boundary": ("twoform", {"strength": "76/3"}, "open"),
        "raised": ("twoform", {"strength": 26}, "confined"),
        "enough": ("critical", {"price": "2.1"}, "minimum"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {
        k: t for k, (_, t, _) in (exports() | updates()).items()
    }


def recipe():
    steps = []

    def add(name, op, src, status, via=None, folder="escape"):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        srcfile = {"search": "demo", "library": "all"}.get(name, name)
        steps.append(
            h + f'file = "../{folder}/{srcfile}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )

    add("search", "run", "twins", "resolved", folder="twins")
    add("library", "export", "search", "built", "valley", folder="valley")
    for k, (_, s) in cases().items():
        add(k, "run", "escape", s)
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "escape")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
