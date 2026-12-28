"""Study 079. Exact numbers after exploration, one-day time unit."""

import tomllib

from .anchor_inputs import RESPONSE, ROOT, UNIT_DOWN
from .hierarchy_inputs import geometry, limits, readings
from .holdout_inputs import observations

FLOW = ROOT / "examples/workflow/mixing.toml"
SUPPORT = [[9, -1], [11, 1], [33, -1], [35, -1], [80, 1], [95, -1]]
CASES = {"calibration": (40, 6000, 2), "period": (0, 6250, 2), "tolerance": (0, 6000, "2.003")}
# Slow and fast periods, rational tangent, two quadratures for each field, drift,
# intercept, Sr4 offset, gate multiplier. Every row is tested after rounding.
WAVES = {
    "a": "7600 134.080166 0.1712763 22.1986599 12.7347396 0.3464331 -0.2041779 0.054482389 445.18 0 2",
    "b": "7600 139.407517 0.1544561 22.6468251 11.4248748 0.3796716 -0.1858617 0.053353195 448.85 0 2",
    "wide": "8500 139.462654 0.1612279 26.7915339 9.5806211 0.3727633 -0.1964757 0.067187164 413 0 2",
    "early": "6384.57639 109.158244 -0.24131904 21.68992599 -5.30077847 0.30636413 -0.05194992 0.009493323 635.554919 0 2",
    "jump": "6000 109.155356 -0.22023469 20.58383383 -2.25890013 0.31189549 -0.05550535 0.038857886 617.358718 53.43103 2",
    "loose": "6000 109.062795 -0.23604758 20.43538023 -4.45691862 0.30748146 -0.05271949 0.017652244 621.792219 0 2.004916",
    "full": "7050.89065 108.905378 -0.19940256 22.53352207 -8.34949985 0.31913885 -0.03941939 0.008140931 624.941926 0 2",
    "north": "7600 139.8672 0.1762512 24.4798142 7.6935245 0.3705931 -0.1934957 0.071676 423.8 0 2",
    "south": "7600 138.6709 -0.1919757 22.7355251 -12.1330515 0.3843869 -0.148876 0.013134 621.88 0 2",
    "mild": "6000 108.922302 -0.23817578 20.43484527 -4.58403513 0.30695198 -0.04982525 0.016265693 622.44055 0 2.009833",
}


def request(data, name):
    from physics_cas.mixing_bounds import reduce_series

    j, t, k = CASES[name]
    tab = reduce_series(readings(data, k, "both"), SUPPORT)
    return {
        "data": {"contrasts": [r.record() for r in tab]},
        "turn": [0, 1, 2],
        "jump": j,
        "law": limits() | {"period": t},
        "geometry": geometry(),
    }


def trial(name):
    s, f, t, p1, p2, q1, q2, d, c, j, _ = WAVES[name].split()
    item = {
        "wave": {
            "reference": 58280,
            "slow": s,
            "fast": f,
            "tangent": t,
            "p": [p1, p2],
            "q": [q1, q2],
            "offset": c,
            "drift": d,
        },
        "jump": j,
        "law": limits() | {"period": s, "gain": str(UNIT_DOWN * RESPONSE)},
    }
    if j != "0":
        item["shifts"] = {"Sr4": "-" + j}
    return item


def addition():
    tables = observations()
    return {
        "data": {
            "series": tables["network"]["series"]
            | {"Srnew": tables["ptb"]["series"]["PTB_E3_Sr3_new"]},
            "multiplier": 2,
        }
    }


def load(key):
    return tomllib.loads((ROOT / f"examples/mixing/{key}.toml").read_text())
