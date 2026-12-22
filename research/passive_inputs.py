"""Study 037. Build delayed sensor controls and GWOSC GW150914 excerpts."""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

from physics_cas.passive_models import check

from .profile_inputs import serialize

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/passive"
DATA = ROOT / "research/data/gw150914.txt"
FULL = ROOT / "research/data/gw150914_nr.txt"
URL = "https://gwosc.org/GW150914data/P150914/"
FILES = {
    "NR": (
        "fig2-unfiltered-waveform-H.txt",
        2836,
        "5491333215efa58d2423bf7467fd5b2c4e919b9d0523f81fe0fc2376e30667dd",
    ),
    "H": (
        "fig1-observed-H.txt",
        2837,
        "3ce5475160fd6b39c41205c2055bfaf4e507981721a2eb4c5df0c99e2fa48d94",
    ),
    "L": (
        "fig1-observed-L.txt",
        2724,
        "dc41302512f3e28336680030a255cc1f4fb3ec43ea5267cc044c9015051ecd85",
    ),
}
# Tick spacing 16 / 16384 s. Shift panels are specified before fitting.
STARTS = (-32, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20)
SHIFTS = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [0, 2, 4], [0, 3, 6], [0, 4, 8]]


def extract(folder):
    lines = [
        "# GWOSC / LIGO, Virgo and KAGRA. GW150914, CC BY 4.0. See research/037-passive.md.",
        "# channel, offset in ticks, zero-based data row, seconds, strain x 10^21. Subsampled without filtering.",
    ]
    for c, (name, anchor, digest) in FILES.items():
        content = (folder / name).read_bytes()
        check(sha256(content).hexdigest() == digest)
        records = [row.split() for row in content.decode().splitlines()[1:]]
        if c == "NR":
            check(max(range(len(records)), key=lambda i: abs(Q(records[i][1]))) == anchor)
            peak = Q(records[anchor][0])
        else:
            target = peak - (Q(69, 10000) if c == "L" else 0)
            check(min(range(len(records)), key=lambda i: abs(Q(records[i][0]) - target)) == anchor)
        for t in sorted({k + j for k in STARTS for j in range(16)}):
            i = anchor + t * 16
            at, x = records[i]
            check(abs(Q(at) - Q(records[anchor][0]) - Q(t, 1024)) < Q(1, 10**14))
            lines.append(f"{c} {t} {i} {at} {x}")
    return "\n".join(lines) + "\n"


def archive():
    values = {}
    times = {}
    for line in DATA.read_text().splitlines():
        if line.startswith("#"):
            continue
        c, t, i, at, x = line.split()
        t = int(t)
        check(int(i) == FILES[c][1] + 16 * t and (c, t) not in values)
        values[c, t] = str(Q(x))
        times[c, t] = Q(at)
    check(all(abs(t - times[c, 0] - Q(i, 1024)) < Q(1, 10**14) for (c, i), t in times.items()))
    return values


def fine_grid(folder=None, write=False):
    name, anchor, digest = FILES["NR"]
    # Cover the five windows spanning the change of status.
    start = anchor + 4 * 16
    end = anchor + (8 + 16) * 16
    if folder:
        raw = (folder / name).read_bytes()
        check(sha256(raw).hexdigest() == digest)
        src = (
            "# GWOSC / LIGO, Virgo and KAGRA. GW150914 Fig. 2, CC BY 4.0. See research/037-passive.md.\n"
            f"# {name}, data rows [{start}, {end}), zero based. Seconds and strain x 10^21.\n"
            + "\n".join(raw.decode().splitlines()[start + 1 : end + 1])
            + "\n"
        )
        if write:
            FULL.write_text(src)
        check(FULL.read_text() == src)
    table = [line.split() for line in FULL.read_text().splitlines() if not line.startswith("#")]
    check(len(table) == end - start)
    check(
        all(
            abs(Q(t) - Q(table[0][0]) - Q(i, 16384)) < Q(1, 10**14)
            for i, (t, _) in enumerate(table)
        )
    )
    return [str(Q(x)) for _, x in table]


def dense(start=6):
    i = (start - 4) * 16
    check(4 <= start <= 8)
    return record(["NR"], start) | {
        "fine": {"factor": 16, "series": {"NR": fine_grid()[i : i + 256]}}
    }


def record(channels, start, hidden=False):
    ys = archive()
    return {
        "error": "1/100",
        "series": {c: [ys[c, t] for t in range(start, start + 12)] for c in channels},
        "shifts": SHIFTS,
        "sinusoid": True,
        "tests": [
            [c + str(t), c, t, "?" if hidden else ys[c, start + t]]
            for c in channels
            for t in range(12, 16)
        ],
    }


def sensors(*, hidden=False, wide=False):
    # Independent generator in normal coordinates, not the fitted transition.
    u = [Q(1), Q(1, 2)]
    v = [Q(-1, 2), Q(1, 4)]
    for _ in range(14):
        u.append(u[-1] / 2 - Q(9, 16) * u[-2])
        v.append(-Q(3, 4) * v[-1] - Q(9, 16) * v[-2])
    readings = {
        "E": [3 * x - y for x, y in zip(u[1:], v[1:], strict=True)],
        "G": [x + 3 * y for x, y in zip(u, v, strict=True)],
    }

    def model(name, k, mixed=False):
        mat = [
            [k[0][0], k[0][1], "-9/16", "0"],
            [k[1][0], k[1][1], "0", "-9/16"],
            ["1", "0", "0", "0"],
            ["0", "1", "0", "0"],
        ]
        w = [["3", "-1"], ["1", "3"]] if mixed else [["1", "0"], ["0", "1"]]
        return {
            "name": name,
            "transition": mat,
            "limit": "4",
            "calibration": "1" if wide else "1/100000",
            "propagation": "1/1000000",
            "sensors": {"E": [0, w[0] + ["0", "0"]], "G": [1, w[1] + ["0", "0"]]},
        }

    a = [["3/8", "3/8"], ["3/8", "-5/8"]]
    diagonal = [["1/2", "0"], ["0", "-3/4"]]
    return {
        "error": "1/1000",
        "series": {c: list(map(str, ys[:8])) for c, ys in readings.items()},
        "shifts": [[0, 1, 2], [0, 1, 2, 3], [0, 1, 2, 3, 4]],
        "models": [
            model("direct", a),
            model("separate", diagonal),
            model("mixed", diagonal, True),
            model("oneway", [a[0], ["0", a[1][1]]]),
        ],
        "lift": ["direct", "relay"],
        "tests": [
            [c + str(t), c, t, "?" if hidden else str(ys[t])]
            for c, ys in readings.items()
            for t in (8, 10)
        ],
    }


def cases():
    return {
        "source": sensors(hidden=True),
        "opened": sensors(),
        "wide": sensors(wide=True),
        "peak": record(["NR"], 0),
        "blind": record(["NR"], 6, True),
        "late": record(["NR"], 6),
        "dense": dense(),
        "detectors": record(["H", "L"], 0),
    }


def rebuild(write=False, folder=None):
    fine_grid(folder, write)
    if folder:
        text = extract(folder)
        if write:
            DATA.write_text(text)
        check(DATA.read_text() == text)
    for name, spec in cases().items():
        label = (
            "GWOSC GW150914, CC BY 4.0. See research/037-passive.md."
            if spec.get("sinusoid")
            else "Synthetic delayed sensors. See research/037-passive.md."
        )
        src = serialize(spec, label).replace("research.profile_examples", "research.passive_inputs")
        path = EXAMPLES / (name + ".toml")
        if write:
            path.write_text(src)
        check(path.read_text() == src)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    p.add_argument("--local", type=Path)
    args = p.parse_args()
    rebuild(args.write, args.local)
