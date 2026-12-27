"""Study 075. Common units are one day and 10^-18. The two samples need not overlap."""

import tomllib
from datetime import date

from physics_cas.tone_data import PI

from .budget_inputs import CASES, PI_UP, RESPONSE, ROOT, UNIT
from .reciprocity_inputs import geometry

FLOW = ROOT / "examples/workflow/anchor.toml"
ARTICLE = "https://doi.org/10.1088/1361-6382/ac84be"
PDF = "https://arxiv.org/pdf/2209.15488"
DIGEST = "b5616529ea9fa33deed012fcdaa8442f147a6e1940f5ec7d4a60c9f878c58112"
# For an upper estimate of the fraction use a lower conversion factor.
UNIT_DOWN = UNIT * PI / PI_UP
REFERENCE = 58400
TRIAL = {
    "reference": REFERENCE,
    "period": 131,
    "slow": 100000000,
    "background": 380,
    "offset": "541.7",
    "drift": "0.12",
    "cos": "8.1",
    "sin": "0.3",
    "slow_center": 0,
}
DECADE = {
    "reference": REFERENCE,
    "period": "130.7",
    "slow": 6000,
    "background": "6.38",
    "offset": "541.566",
    "drift": "0.11865",
    "cos": "7.968",
    "sin": "0.229",
    "slow_center": -127,
}
PROVIDERS = ("combined", "adam", "mecm")
PASS = ("toy", "hit", "survey", "standard", "tight", "middle", "loose", "limited", "distant")
COMPARE = ("adam", "mecm", "full", "negative", "spare", "broader")
MODELS = ("bare", "survey", "many", "escape")


def day(text):
    return (date.fromisoformat(text) - date(1858, 11, 17)).days


def mixture(n=4):
    return {"geometry": geometry() | {"source": "Earth"}, "pair": "TA6V_PtRh", "dormant": n}


def energy(f, losses=0, variation=10, limit=None):
    k = {"unit": str(UNIT), "fraction": str(f), "losses": losses, "variation": variation}
    if limit:
        k["floor"] = str(2 * PI / limit)
    return k


def local():
    return {
        "toy": {
            "law": {"lower": 1, "upper": 1, "norm": 1},
            "clock": {"readings": [[0, 0, 1], [1, 2, 1], [2, 0, 1]], "multiplier": 0},
        },
        "hit": {"segments": {"local": [1, 1, 1]}, "energy": {"unit": 1, "fraction": "3/4"}},
        "bare": mixture(0),
        "survey": mixture(),
        "many": mixture(140),
        "escape": mixture(141),
    }


def scale(reduced, n):
    return reduced | {"losses": n}


def setup(clocks, providers):
    def combine(name="standard", *, q=0, source="combined", **kwargs):
        return {
            "clock": scale(clocks[name], q),
            "segments": providers[source],
            "energy": energy(**kwargs),
        }

    full = {
        k: [day("2016-04-25"), day("2018-10-19"), u]
        for k, (_, _, u) in providers["combined"].items()
    }
    return local() | {
        "standard": combine(f="1/5000000"),
        "tight": combine("tight", q=2, f="1/100000000", losses=2),
        "middle": combine("middle", q=1, f="1/10000000000", losses=1),
        "loose": combine("loose", f=0),
        "limited": combine(f="1/100", limit=3650),
        "distant": combine(f="1/100", limit=3653),
        "spare": combine(f="1/5000000", q=2, losses=2),
        "broader": combine(f="1/500000"),
        "negative": combine(f="1/5000000", variation=1000),
        "adam": combine(f="1/5000000", source="adam"),
        "mecm": combine(f="1/5000000", source="mecm"),
        "full": combine(f="1/5000000") | {"segments": full},
    }


def archived():
    def load(k):
        return tomllib.loads((ROOT / f"examples/anchor/{k}.toml").read_text())

    cases = {k: load(k)["clock"] for k in CASES}
    data = {k: load(k if k != "combined" else "standard")["segments"] for k in PROVIDERS}
    return setup(cases, data)


def contrasts(rows):
    return {"span": rows["span"], "response": str(RESPONSE), "rates": rows["rates"]}
