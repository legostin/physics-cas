"""Scalar and transverse probes of a synthetic cell. PVLAS is a separate test."""

from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path

from physics_cas.drive_models import check
from physics_cas.drive_search import serialize

ROOT = Path(__file__).resolve().parents[1] / "examples"
GAUGE = {t + i: c for i in "xyz" for t, c in (("e", 1), ("m", -1))}
SHORT = tuple(map(Q, ("1", "5/4", "1.4995", "1.0005", "1.002")))


def echo(tag, y, s):
    r = (1 - y) / (1 + y)
    returned = s * s * r * r

    def band(z):
        return [str(z * Q(999, 1000) ** 2), str(z * Q(1001, 1000) ** 2)]

    return [
        "power",
        "cell.Y" + tag,
        band(1),
        band(returned),
        [str(s - Q(1, 1000)), str(s + Q(1, 1000))],
    ]


def menu(error="101/100"):
    # Generate from the diagonal metric and a uniform coefficient of F².
    n = {"x": Q(5, 4), "y": Q(3, 2), "z": Q(1)}
    h = Q(6, 5)
    data = {}
    for (i, j, k), s in zip(("xyz", "yzx", "zxy"), (Q(4, 5), Q(9, 10), Q(7, 8)), strict=True):
        data[i + j] = echo(i + j, h * n[k] / n[j], s)
    data["s"] = ["band", "cell.Yxs", ["149/100", "151/100"]]
    return {
        "states": ["cell"],
        "drivers": {"common": GAUGE, "electric": {"ey": 2}, "magnetic": {"mz": -2}},
        "data": data,
        "points": {"n" + k: ["cell.N" + k, error, 1] for k in ("xs", "xy", "ys", "yx", "zs", "zy")},
        "budget": 2,
    }


def blind():
    data = menu()["data"]
    for i, j in permutations("xyz", 2):
        data["ratio" + i + j] = [
            "band",
            "cell.N" + i + j + "/cell.N" + i + "s",
            ["999/1000", "1001/1000"],
        ]
    data["zzfirst"] = ["band", "cell.Nxs", ["124/100", "126/100"]]
    data["zzsecond"] = ["band", "cell.Nzy", ["99/100", "101/100"]]
    return {
        "states": ["cell"],
        "discover": 2,
        "data": data,
        "queries": {"coupling": "cell.Fey", "lapse": "cell.a"},
    }


def split(center, width):
    # Only the first interval is derived from the birefringence reading.
    # The reference band is a modelling assumption, not a PVLAS datum.
    unit = Q(1, 10**23)
    return {
        "states": ["beam"],
        "drivers": {"common": GAUGE, "electric": {"ey": 2}},
        "data": {
            "split": [
                "difference",
                "beam.Nxy/beam.Nxz",
                [str(unit * (center - width)), str(unit * (center + width))],
                ["999/1000", "1001/1000"],
            ]
        },
        "queries": {"ratio": "beam.Nxy/beam.Nxz"},
    }


def cases():
    spec = menu()
    reports = {
        "plan": spec,
        "blind": blind(),
        "noisy": menu("21/20"),
        "pvlas": split(12, 17),
        "injection": split(Q(5, 2), 1),
    }
    parts = {"fields": {"model": "law0", "branch": 3, "state": "cell", "axis": "x"}}
    for driver, z in (("common", "1"), ("magnetic", "5/6"), ("electric", "36/25")):
        parts["read_" + driver] = {"opened": {"nxs": "5/4", "nzy": z}}
        reports[driver] = spec | parts["read_" + driver]
    return reports, parts


def rebuild(write=False):
    studies, parts = cases()
    for name, row in (studies | parts).items():
        path = ROOT / "optics" / (name + ".toml")
        txt = serialize(row)
        if write:
            path.write_text(txt)
        check(path.read_text() == txt)
    return studies, parts


if __name__ == "__main__":
    rebuild(True)
