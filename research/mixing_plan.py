"""Frozen before reading the two numerical files of DOI 10.7795/720.20211028."""

from fractions import Fraction as Q

from physics_cas import lab
from physics_cas.mixing_cover import check

from .mixing_inputs import RESPONSE, ROOT, load, trial

PATH = ROOT / "reports/mixing/transfer.json"


def plan():
    channels = {
        "E3_E2": {"both": str(Q("6.95") / RESPONSE)},
        "E3_Cs": {
            k: str((Q("8.78") - Q(".961") * z) / RESPONSE)
            for k, z in (("mixPPP", 5), ("mixPPN", -5))
        },
    }
    fields = {}
    for k in ("a", "b"):
        check(trial(k) == load(k))
        fields[k] = trial(k)["wave"]
    return {
        "doi": "10.7795/720.20211028",
        "models": fields,
        "channels": channels,
        "variables": "fractional 1e-18",
        "input": "oscillatory part only",
        "controls": ["zero"],
        "primary": "E3_E2",
        "nuisance": "offset per file",
        "secondary": ["E3_Cs", "affine per file"],
        "gates": [1, 2, 3],
        "gate": 2,
        "max_interval_error": "1/1000",
        "no_duration_radius_days": "1/2",
        "sensitivity_radius_days": [0, 5, 30],
        "protocol": "research/079-transfer-plan.md",
    }


def frozen():
    result = plan()
    check(PATH.read_text() == lab.encode(result))
    return result
