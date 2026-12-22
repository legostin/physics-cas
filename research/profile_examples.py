"""Offline examples for Study 034. Local readings are generated before fitting."""

import argparse
from fractions import Fraction as Q

from physics_cas.profile_models import check

from .profile_inputs import EXAMPLES, catalog, galaxy, serialize


def signal(u):
    return u / (12 + 20 * u)


def instrument(u):
    a = (1 - u) ** 2
    b = a * (1 + signal(u))
    x = u * u * a
    # Four observations at each radius. X = u^2 H is a local nuisance.
    channels = {
        "A": "12/100*K-X-8/100*CA",
        "B": "17/100*K-X-9/100*CB",
        "low": "12/100*K-X",
        "wide": "30/100*K-X",
    }
    names = ["X", "K", "CA", "CB"]
    data = []
    factor = 1 if u == Q(1, 5) else Q(1, 5)
    for label, e, c in (("A", 12, 8 * a), ("B", 17, 9 * b), ("low", 12, 0), ("wide", 30, 0)):
        y = (e - Q(c)) / 100 - x
        err = Q(2 if c else 5, 100000) * factor
        check(y > err)
        data.append([label.lower(), label, [], str(y), str(err)])
    for name in names:
        channels[name] = name
        data.append(
            ["pos" + name, name, [], *(["0.50005", "0.49995"] if name == "X" else ["1", "1/2"])]
        )
    return {
        "parameters": names,
        "channels": channels,
        "data": data,
        "nuisance": ["X", "K"],
        "anchors": ["a", "b", "low", "wide"],
        "effects": {"composition": ["CB-CA", "CA"]},
    }


def scalar():
    result = {
        "shapes": ["zero", "linear", 1, "rising"],
        "bounds": {"bias": ["-1/10000", "1/10000"]},
        "data": [],
        "tests": [],
    }
    for i in range(1, 6):
        u = Q(i, 20)
        local = {"effect": "composition", "local": instrument(u)}
        result["tests" if i == 3 else "data"].append(
            [f"u{i}", [str(u - Q(1, 1000)), str(u + Q(1, 1000))], local, "1", {"bias": "1"}]
        )
    return result


def examples():
    groups = catalog()

    def eso():
        return galaxy(groups["ESO116-G012"], hidden=True, shape=[2, 3, "rising"])

    blind = eso()
    blind["tests"][0][2:4] = ["?", "0"]
    return {
        "scalar": (
            scalar(),
            "Synthetic composition effect from two matter and two light channels.",
        ),
        "ngc": (galaxy(groups["NGC3109"], shape=[2, 3]), "SPARC 2016 / NGC3109."),
        "blind": (blind, "SPARC 2016 / ESO116-G012. Second radius withheld."),
        "eso": (eso(), "SPARC 2016 / ESO116-G012. Second radius revealed."),
    }


def rebuild(write=False):
    for name, (model, header) in examples().items():
        path = EXAMPLES / (name + ".toml")
        content = serialize(model, header)
        if write:
            path.write_text(content)
        check(path.read_text() == content)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    rebuild(parser.parse_args().write)
