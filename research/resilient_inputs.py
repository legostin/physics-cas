"""Convert the six radial DESI DR2 distances without introducing synthetic responses."""

from fractions import Fraction as Q
from pathlib import Path

from physics_cas.drive_search import serialize
from physics_cas.resilient_models import check

from .enclose_inputs import cosmology
from .transport_inputs import BAO

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/resilient"


def menu():
    opts = {}
    for j in range(1, 11):
        x = 1 + Q(j, 4)
        opts[f"z{j:02}"] = [f"run{j}", [str(x**i) for i in range(5)], str((8 + 3 * x**3) / 100), 1]
    return {
        "terms": 2,
        "faults": 1,
        "target": ["-2", "-1", "0", "1", "2"],
        "precision": True,
        "options": opts,
    }


def curve(mult=Q(1)):
    rows = []
    for name, z, _, _, v, e, _ in map(str.split, BAO.splitlines()):
        x = 1 + Q(z)
        lo, hi = [Q(10000) / (x * (Q(v) + s * mult * Q(e))) ** 2 for s in (1, -1)]
        check([str(lo * x**2), str(hi * x**2)] == cosmology(mult)["readings"][name])
        rows.append([name, name, str(x), str(lo), str(hi)])
    return {"curve": rows, "growth": "2", "faults": 1}


def rebuild(write=False):
    for name, spec in (
        ("menu", menu()),
        ("shape", curve() | {"bracket": ["3", "4"], "digits": 10}),
        ("wide", curve(Q(5, 4))),
    ):
        source = serialize(spec)
        path = EXAMPLES / (name + ".toml")
        if write:
            path.write_text(source)
        check(path.read_text() == source)
