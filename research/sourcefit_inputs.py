"""Controlled pairs of actions. The inverse never receives their parameters."""

import argparse
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from .campaign_inputs import write
from .orbit_inputs import inputs as source
from .remeasure_inputs import three


def offset(driver, sources, radius="1/10000"):
    return {"driver": {driver: "1"}, "sources": sources, "range": ["-" + radius, radius]}


def released(second=False, factor=None):
    def weights(c):
        return {"Sun": "1"} if factor is None else {"Sun": "1", "Aux": str(c), "Clone": "1"}

    modes = {"solar": offset("alpha", weights(1))}
    if second:
        modes["matter"] = offset("q", weights(factor))
    return {"release": modes}


def toy(c):
    spec = three((2, 2), (3, 3), (c, c))
    del spec["bands"]
    spec["coupled"]["sources"]["C"]["charge"]["y"] = "0"
    spec["release"] = {"offset": offset("y", {"C": "1"}, "2")}
    spec["exact"] = {"a": "2", "b": "3", "c": str(c)}
    return spec


def inputs():
    old = source()
    aux = deepcopy(old["ordinary"])
    aux["budget"] += 1
    aux["sources"]["Aux"] = aux["sources"]["Lab"]
    aux["sources"]["Clone"] = aux["sources"]["Lab"]
    aux["probes"]["auxTi"] = aux["probes"]["labTi"] | {"source": "Aux"}
    aux["probes"]["cloneTi"] = aux["probes"]["labTi"] | {"source": "Clone"}
    h = aux["effects"]["nuclear"]
    h["auxTi"] = h["labTi"]
    h["cloneTi"] = h["labTi"]
    a = aux["probes"]["labTi"]["response"]
    shared = 11 * Q(a["q"]) + 3 * Q(a["alpha"])
    lab = Q(old["exact3"]["exact"]["labTi"])

    def answer(factor):
        # A different latent model than 066. Here delta_alpha = 0,
        # delta_q = 3/11 x 10^-6. All seven earlier answers remain identical.
        key = "auxTi" if factor == 2 else "cloneTi"
        return {"more": {key: str(lab + factor * Q(3, 10**6) * shared)}}

    return {
        "separated": toy(5),
        "zero": toy(2),
        "read": {"tested": {"clock": ["4", "4"]}},
        "free": released(),
        "double": released(True),
        "fourth": aux,
        "diverse": released(True, 2),
        "copy_read": answer(1),
        "diverse_read": answer(2),
        "clock": {"tested": {"optical": ["1.5042", "1.5043"]}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=Path, required=True)
    target = parser.parse_args().write
    target.mkdir(parents=True, exist_ok=True)
    write(target, inputs)
