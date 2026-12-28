"""Transfer the two-field norm to the published satellite cuts of study 075."""

import json
import tomllib
from fractions import Fraction as Q

from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave, norm2

from .anchor_controls import coefficients
from .mixing_inputs import RESPONSE, ROOT, trial


def mission(name):
    return mission_wave(trial(name)["wave"])


def mission_wave(wave):
    w = Wave.load(wave)
    norm = (norm2(w.p) + norm2(w.q)) / RESPONSE
    meta = json.loads((ROOT / "reports/anchor/source.json").read_text())["mission"]
    q, a, d, h = list(coefficients())[-1]
    lower = -meta["lower_at_most"]
    limits = {}
    for k in ("adam", "mecm"):
        r = tomllib.loads((ROOT / f"examples/anchor/{k}.toml").read_text())["segments"]
        check(len(r) == meta["segments"] == 19)
        limits[k] = min(Q(v[2]) * Q(meta["gain_min"]) for v in r.values())
    result = {}
    for label, D in (("mixPPP", -5), ("mixPPN", 5)):
        s, delta = q * D - a, d * D - h
        # 2|xy| <= x²+y², hence valid for every phase and rotation.
        cap = abs(delta) * (1 + abs(s)) * norm * 10 * Q("1.02")
        check(cap < min(lower, *limits.values()))
        result[label] = str(cap)
    return {
        "abs_upper": result,
        "norm_squared": str(norm),
        "segments": 19,
        "limits": {k: str(v) for k, v in limits.items()},
        "negative": -lower,
    }
