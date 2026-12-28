"""Study 081. Consequences computed from a few one-sided constraints on E3/Sr."""

import json
import tomllib
from functools import lru_cache

from physics_cas import predict
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import Row, check

from .hierarchy_inputs import geometry, limits, readings
from .mixing_inputs import ROOT, addition
from .relay_inputs import FLOW as RELAY

FLOW = RELAY.with_name("predict.toml")
EX = ROOT / "examples/predict"
OUT = ROOT / "reports/predict"
REFERENCE = 58280
SUPPORT = [
    [9, -1],
    [11, 1],
    [33, -1],
    [35, -1],
    [62, 1],
    [75, 1],
    [78, 1],
    [80, 1],
    [95, 1],
    [95, -1],
    [97, -1],
    [101, -1],
]
CONTROL = "580880/416833"
# Slow-period ceiling, sampling, question, source columns, source k, energy fraction, jump.
CASES = {
    "order": (7910, "some", "order", 102, 2, "1/100", 0),
    "size": (7600, "some", "size", 102, 2, "1/100", 0),
    "fixed": (7600, "some", "fixed", 102, 2, "1/100", 0),
    "some": (8750, "some", "control", 102, 2, "1/100", 0),
    "centers": (9300, "center", "control", 102, 2, "1/100", 0),
    "entire": (9700, "all", "control", 102, 2, "1/100", 0),
    "joint": (7600, "some", "control", 102, "2.005", "207/20000", 4),
    "wider": (7600, "all", "control", 102, "2.01", "11/1000", 0),
    "jump": (7600, "some", "control", 102, 2, "1/100", 10),
}
WITNESSES = {
    "short": (8900, "some", 102),
    "mid": (9420, "center", 102),
    "fast": (9750, "all", 102),
    "long": (10829, "all", 102),
    "drop": (8600, "all", 101),
    "first": (7600, "all", 94),
}


def params(name):
    if name in CASES:
        return CASES[name]
    t, mode, n = WITNESSES[name]
    return t, mode, "control", n, 2, "1/100", 0


def load(name):
    return tomllib.loads((EX / f"{name}.toml").read_text())


@lru_cache(maxsize=1)
def previous():
    r = json.loads((ROOT / "reports/relay/standard.json").read_text())
    check(r["channels"]["E3_E2"]["null"]["some"]["required"] == [CONTROL] * 2)
    return r


def query(mode, kind):
    ask = "order" if kind in ("order", "size") else mode
    req = {"channel": "E3_E2", "profile": "mixPPP", "epoch": REFERENCE, "ask": ask}
    target = predict.control(previous(), req)
    if kind == "size":
        target["maximum"] = "3"
    if kind == "fixed":
        target["gate"] = "1.55"
    return target


def source(raw, name):
    T, mode, kind, n, k, f, j = params(name)
    old = compile_rows(readings(raw, k, "both"))
    append = compile_rows(addition()["data"] | {"multiplier": k})
    records = (old + append)[:n]
    check(len(old) == 98 and len(append) == 4 and len(records) == n)
    origin = records[9][4]
    rows = []
    for i, s in SUPPORT:
        if i < n:
            t, l, h, y, z, g, _ = records[i]
            rows.append(
                Row(t - REFERENCE, (h - l) / 2, (y if s == 1 else z) - origin, s, g).record()
            )
    src = {
        "data": {"contrasts": rows},
        "turn": [0, 1, 2],
        "law": limits() | {"period": T, "fraction": f},
        "jump": j,
        "geometry": geometry(),
    }
    return {"source": src, "sampling": mode, "target": query(mode, kind)}, origin
