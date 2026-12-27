"""Study 074. Measured isotope masses, stipulated source compositions and synthetic outcomes."""

from fractions import Fraction as Q

from physics_cas.reciprocity_modes import generate

from .calibrate_inputs import materials
from .coherence_inputs import ROOT
from .mirror_inputs import two_sources
from .orbit_inputs import sources

FLOW = ROOT / "examples/workflow/reciprocity.toml"
PAIRS = ("Be_V", "V_Pt")
FOUR = tuple(s + "__" + p for s in ("Earth", "Sun") for p in PAIRS)


def geometry():
    return two_sources() | {"sizes": [2]}


def toy():
    return {
        "fields": ["x", "y"],
        "sources": ["A", "B"],
        "bodies": {"A": {"x": 1}, "B": {"y": 1}, "O": {}},
        "pairs": {"p": ["A", "O"], "q": ["B", "O"]},
        "targets": {"separate": {"x": 2, "y": 1}, "invisible": {"x": 1, "y": 1}},
    }


def hidden(extra=None):
    table, _ = generate(geometry())
    charges = {k: str(row["electron"]) for k, row in materials().items()}
    charges.update({k: row["charge"]["electron"] for k, row in sources().items()})
    for k, row in table["bodies"].items():
        row["electron"] = charges[k]
    table["fields"].append("electron")
    table["free_signals"] = ["electron"]
    if extra:
        table["sources"] = [*table["sources"], extra]
    return table


def synthetic(spectator, *, hold=False):
    cfg = geometry()

    def coupling(name):
        q = cfg["bodies"][name]
        return 6 * Q(q["qcd"]) + Q(q["alpha"])

    results = {}
    keys = (
        [s + "__" + k for s in cfg["source"] for k in cfg["pairs"] if s + "__" + k not in FOUR]
        if hold
        else FOUR
    )
    for key in keys:
        s, k = key.split("__")
        i, j = cfg["pairs"][k]
        # All three sectors choose (+,+) on the background coordinates.
        # Wrapping a third (+) with zero background adds a common exchange.
        y = 2 * (coupling(i) - coupling(j)) * (1 - spectator * coupling(s))
        results[key] = [str(y), "1/100000"]
    return {"later" if hold else "opened": results}


def inputs():
    injected = synthetic(1)
    changed = synthetic(1, hold=True)
    key = "Sun__TA6V_PtRh"
    changed["later"][key][0] = str(Q(changed["later"][key][0]) + Q(1, 1000))
    missing = {"opened": {k: v for k, v in injected["opened"].items() if k != FOUR[-1]}}
    return {
        "toy": toy(),
        "models": geometry(),
        "survey": {"geometry": geometry()},
        "null": {"opened": {name: [0, "1/2000"] for name in FOUR}},
        "injected": injected,
        "bare": synthetic(0),
        "missing": missing,
        "unrestricted": {"symmetric": False},
        "single": {"geometry": geometry() | {"source": "Earth"}},
        "later": synthetic(1, hold=True),
        "changed": changed,
        "electron": hidden(),
        "third": hidden("Be"),
    }
