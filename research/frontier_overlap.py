"""Compare reports 108–111 with the archived v1.0.0 census, without using its code."""

import csv
import hashlib
import json
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from physics_cas.flux import image

REPORTS = Path(__file__).resolve().parents[1] / "reports"
DIGEST = "fb64a0179262c1a943fcb5cc421e19e6624a7efcca0184e72ea732daa7977664"


def walk(obj):
    if isinstance(obj, dict):
        if obj.keys() >= {"center", "energy", "flux", "proof"}:
            yield obj
        else:
            for v in obj.values():
                yield from walk(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from walk(v)


def collect():
    entries = defaultdict(set)
    for name in ("flux", "dilation", "matching", "isotone"):
        for path in (REPORTS / name).glob("*.json"):
            for row in walk(json.loads(path.read_text())):
                key = tuple(row["flux"])
                bounds = tuple(map(Fraction, row["energy"]))
                entries[key].add(bounds)
    return entries


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Expected the original census_proof.csv of v1.0.0, including CRLF")
    census = defaultdict(list)
    with path.open(newline="") as f:
        for row in csv.DictReader(f):
            if row["six_times_tilt"] == "5":
                key = tuple(int(row[k]) for k in ("l1", "l2", "g_eff"))
                census[key].append(
                    tuple(Fraction(int(row[k]), 10**16) for k in ("V_lo_1e-52", "V_hi_1e-52"))
                )
    counts = defaultdict(int)
    for (x, y, g), pairs in sorted(collect().items()):
        if not image(x, y, g):
            counts["outside the lattice"] += 1
            continue
        if all(hi < 0 for _, hi in pairs):
            counts["negative energy"] += 1
            continue
        key = (x, y, g) if x >= 0 else (-x, -y, g)
        if not all(0 < lo <= hi for lo, hi in pairs):
            raise ValueError(f"Ambiguous sign or invalid bounds {key}")
        for lo, hi in pairs:
            matches = [(a, b) for a, b in census[key] if a <= lo <= hi <= b]
            if len(matches) != 1:
                raise ValueError(f"Expected unique containment {key} {lo} {hi}, got {matches}")
        counts["contained"] += 1
        print((x, y, g), "in", key)
    expected = {"contained": 33, "negative energy": 7, "outside the lattice": 2}
    if dict(counts) != expected:
        raise ValueError(f"Unexpected report coverage {dict(counts)}")
    return dict(counts)


if __name__ == "__main__":
    print(check(Path(sys.argv[1])))
