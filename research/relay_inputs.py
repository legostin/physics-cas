"""Study 080. PTB dataset by Lange et al. See research/data/lange2021.md for attribution."""

import hashlib
import tomllib
import zipfile
from fractions import Fraction as Q

from physics_cas.relay_fit import check

from .mixing_inputs import ROOT
from .mixing_plan import PATH, frozen

FLOW = ROOT / "examples/workflow/relay.toml"
COMMIT = "9df3b9bb9938bdc63062fe6558843292b73754a6"
PACKET = "d4e510eda56fd4a22e71633016dde5cd97d6366696d60700d9d0ba5ef10e7ec6"
PROTOCOL = "cb190258e19cd5e13380db5c3a8f9cf71430de4eede77130964b1cd60f3128a4"
ZIP = ROOT / "research/data/lange2021.zip"
HASH = "3f38135ebfab1375391195c282aa1980a76657ba9125b59e6e1cb85695a400e6"
FILES = {"E3_E2": "E3_E2_frequency_ratio_measurement.txt", "E3_Cs": "E3_frequency_measurement.txt"}
REFERENCE = Q("0.932829404530965")
WIDTHS = {"standard": Q(1, 2), "dates": Q(0), "five": Q(5), "month": Q(30)}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source(archive=ZIP):
    check(digest(archive) == HASH)
    with zipfile.ZipFile(archive) as z:
        check("CC-BY 4.0" in z.read("Data/README.txt").decode())
        return {
            k: [line.strip().split("\t") for line in z.read("Data/" + f).decode().splitlines()[1:]]
            for k, f in FILES.items()
        }


def forecast():
    p = frozen()
    check(digest(PATH) == PACKET and digest(ROOT / p["protocol"]) == PROTOCOL)
    check(
        [Q(p["no_duration_radius_days"]), *map(Q, p["sensitivity_radius_days"])]
        == list(WIDTHS.values())
    )
    fixed = p["channels"]
    return {
        "models": p["models"],
        "primary": p["gate"],
        "gates": p["gates"],
        "tolerance": p["max_interval_error"],
        "profiles": {
            n: {"E3_E2": fixed["E3_E2"]["both"], "E3_Cs": v} for n, v in fixed["E3_Cs"].items()
        },
    }


def measurements(raw, radius):
    check(radius >= 0 and set(raw) == set(FILES))
    table = {}
    for label, rows in raw.items():
        ratio = label == "E3_E2"
        check(len(rows) == (11 if ratio else 82))
        out = {}
        for i, cols in enumerate(rows):
            check(len(cols) == (5 if ratio else 4))
            t, y = map(Q, cols[:2])
            s = Q(cols[4] if ratio else cols[2].strip())
            k = Q(10**18) / REFERENCE if ratio else Q(1000)
            name = f"r{i:03d}"
            if not ratio:
                check(cols[3] in ("CSF1 of PTB", "CSF2 of PTB"))
                name = cols[3][:4] + "_" + name
            out[name] = list(map(str, (t - radius, t + radius, y * k, s * k)))
        table[label] = out
    return {"observations": table}


def local():
    # xy at 0,2,4 is 2,0,-2. The two receiving channels use
    # different gains and levels. The originating line must not be carried over.
    links = {
        "primary": 2,
        "gates": [1, 2, 3],
        "profiles": {"first": {"x": 3, "y": -2}, "other": {"x": 3, "y": 2}},
    }
    good = {
        "observations": {
            "x": {"start": [0, 0, 16, 1], "mid": [2, 2, 10, 1], "end": [4, 4, 4, 1]},
            "y": {"start": [0, 0, -6, 1], "mid": [2, 2, -2, 1], "end": [4, 4, 2, 1]},
        }
    }
    false = {
        "observations": {
            "x": good["observations"]["x"],
            "y": {"start": [0, 0, 7, 1], "mid": [2, 2, -2, 1], "end": [4, 4, 2, 1]},
        }
    }
    return {"links": links, "good": good, "bad": false}


def inputs():
    raw = source()
    return local() | {"frozen": forecast()} | {k: measurements(raw, v) for k, v in WIDTHS.items()}


def load(k):
    return tomllib.loads((ROOT / f"examples/relay/{k}.toml").read_text())
