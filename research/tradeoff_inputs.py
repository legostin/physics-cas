"""Exact curves at fixed total weight and field fraction."""

import tomllib

import sympy as sp

from physics_cas.tradeoff_problem import rows, terms

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/tradeoff"
OUT = ROOT / "reports/tradeoff"
FLOW = ROOT / "examples/workflow/tradeoff.toml"
x, y, z, e = sp.symbols("x y z E")


def form(top, bottom, axes=(x, y, e), direction="max", **opts):
    return {
        "mode": "form",
        "axes": [str(k) for k in axes],
        "weights": [1] * len(axes),
        "direction": direction,
        "numerator": rows(terms(top, axes)),
        "denominator": rows(terms(bottom, axes)),
        **opts,
    }


def cases():
    return {
        "demo": ({"mode": "model"}, "optimal"),
        "contrast": (form(4 * x * y, (x + y + e) ** 2), "optimal"),
        "purity": (form(x**2 + y**2 + e**2, (x + y + e) ** 2, direction="min"), "optimal"),
        "source": (form(x + 2 * e, 2 * (x + y + e)), "optimal"),
        "trio": (
            form(27 * x * y * z, (x + y + z + e) ** 3, axes=(x, y, z, e), depth=6, fan=1),
            "optimal",
        ),
        "ellipse": (form(4 * x * y, x**2 - x * y + y**2 + e**2), "optimal"),
    }


def updates():
    return {
        "low": ("contrast", {"direction": "min"}, "optimal"),
        "corners": ("contrast", {"order": 1}, "excluded"),
        "stopped": ("contrast", {"depth": 0}, "unresolved"),
        "weight": (
            "purity",
            {
                "weights": [1, 3, 2],
                "order": 10,
                "denominator": rows(terms((x + 3 * y + 2 * e) ** 2, (x, y, e))),
            },
            "optimal",
        ),
        "null": (
            "ellipse",
            {"denominator": rows(terms((x - y) ** 2 + e * e, (x, y, e)))},
            "nonpositive",
        ),
        "blank": ("ellipse", {"depth": 0}, "unresolved"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "tradeoff"\nfile = "../tradeoff/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../tradeoff/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
