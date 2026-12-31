"""Optional numerical comparison with the three v1.0.0 census tables.

Use the authors' *search* coordinates as tabulated. These need not be the
refined centres used for the independently published interval certificates.
No external code is imported. Coordinates are relative to the reference
periods L0 in python/potential.py of the pinned revision below.
"""

import csv
import hashlib
import sys
from collections import Counter
from fractions import Fraction as Q
from math import exp, pi, prod
from pathlib import Path

from physics_cas.ceiling import check
from physics_cas.lab import encode

from .frontier_overlap import DIGEST

REV = "80f0df3b606fdd07e9d58bbf076a38b82a74aac6"
FILES = {
    "minima.csv": "b1f4b3f205945e81fc763e5e7e2a3409ef76087f08154ec4a5459767a6c9c783",
    "other_minima.csv": "f62cf33956cbaaa9d34e20bad0f6de8f10768ad879d03f551927b8e6d29165ae",
    "census_proof.csv": DIGEST,
}
REFERENCE = (
    1682355.2936756865,
    8276.3738941395914,
    185.30660754905648,
    122.61728548233967,
    1243.521754460982,
    93.236835855715768,
    196.4917727180146,
)


def read(folder, name):
    path = folder / name
    check(
        hashlib.sha256(path.read_bytes()).hexdigest() == FILES[name],
        f"Expected the original {name}, including CRLF",
    )
    with path.open(newline="") as fp:
        yield from csv.DictReader(fp)


def key(row):
    return tuple(int(Q(row[k])) for k in ("l1", "l2", "g_eff")) + (
        int(row["six_times_tilt"])
        if "six_times_tilt" in row
        else round(6 * float(row.get("tilt", 5 / 6))),
    )


def quantities(row):
    x, y, u, v, f, w, z = [
        a * exp(float(row["log" + b])) for a, b in zip(REFERENCE, "XYUVFWZ", strict=True)
    ]
    dx, dy, dw = [float(row[k]) for k in ("dx", "dy", "dw")]
    r = float(row["V_over_D"])
    n, m, G, _ = key(row)
    b = (2 * pi) ** 3
    l = 8 * b / (u * v * f * z)
    a = 4 * f / (x * y)
    H = 2 * b / (3 * z * (x * u) ** 2)
    P = ((l * dx) ** 2 + (2 * b * n / (3 * x * v * w * z) - l * dw * dx) ** 2) / 4
    T = ((l * dy) ** 2 + (2 * b * m / (3 * y * u * w * z) + l * dw * dy) ** 2) / 4
    C = (G * b / (x * y * f * z) - l * dx * dy) ** 2 / 4
    Y = ((a - l) ** 2 + (l * dw) ** 2) / 4
    D = (Y + P + T + H + C) / (1 + r)
    E = r * D
    volume = prod((x, y, u, v, f, w))
    gauge = 8 * (2 * pi) ** 7 / volume
    planck = volume * z / (8 * (2 * pi) ** 8)
    s = gauge * u * u * v * v * f**3 * w * z / (2 * pi) ** 10
    lower = 16 * (3 - 16 * r - 60 * r * r) / (4 - 69 * r + 180 * r * r)
    edge = 13 - 1248 * r - 1.5 * P / D
    residual = (
        max(
            abs(H + P - T),
            abs(C + 7 * E - H - Y),
            abs(a * (l - a) / 4 - (T + C + E / 2)),
            abs(D - (P + T + 2 * C + 6 * E)),
        )
        / D
    )
    check(0 < 104 * r < 1 and 12 + 143 * r < lower < s < 16 and 16 < s * edge)
    check(abs(s - 16 * a / l) < 1e-12 and abs(gauge * planck * 2 * pi / z - 1) < 1e-12)
    check(residual < 5e-7 and abs(E / planck / float(row["V_M4_4"]) - 1) < 1e-8)
    return {
        "key": list(key(row)),
        "r": r,
        "s": s,
        "bound": max(lower, 16 / edge),
        "slack": s - max(lower, 16 / edge),
    }


def compact(row):
    return {k: format(v, ".10g") if type(v) is float else v for k, v in row.items()}


def compare(folder):
    rows = list(read(folder, "minima.csv")) + list(read(folder, "other_minima.csv"))
    proof = list(read(folder, "census_proof.csv"))
    check(len(rows) == len(set(map(key, rows))) == 18379)
    check(list(map(key, rows)) == list(map(key, proof)))
    data = list(map(quantities, rows))
    broad = [key(r) for r in rows if 190 * Q(r["V_over_D"]) >= 1]
    certified = [key(r) for r in proof if 190 * Q(r["V_over_D_at_least"]) >= 1]
    check(broad == certified)
    return {
        "revision": REV,
        "digests": FILES,
        "rows": len(rows),
        "six_times_tilt": dict(Counter(str(r["key"][3]) for r in data)),
        "at_least_one_over_190_from_lower_endpoints": len(certified),
        "max_r": compact(max(data, key=lambda v: v["r"])),
        "max_s": compact(max(data, key=lambda v: v["s"])),
        "min_s": compact(min(data, key=lambda v: v["s"])),
        "min_slack": compact(min(data, key=lambda v: v["slack"])),
        "max_scaled_stationarity_residual_below": "5e-7",
        "max_relative_energy_discrepancy_below": "1e-8",
        "scope": "Floating-point comparison of rounded tabulated fields. No revalidation of the census, box centres, lattice sums or Hessians.",
    }


if __name__ == "__main__":
    print(encode(compare(Path(sys.argv[1]))), end="")
