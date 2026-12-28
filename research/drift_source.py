"""Check the one-sided contrasts against the original clock data."""

import argparse
import hashlib
from fractions import Fraction as Q
from math import floor
from pathlib import Path

from physics_cas import lab
from physics_cas.casimir_shells import check
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import Row

from .drift_inputs import LABELS, OUT, PRIOR, WINDOWS
from .predict_inputs import load, source
from .predict_source import observations
from .tone_source import HASH, SOURCE, read, select


def digest(rows):
    return hashlib.sha256(lab.encode(rows).encode()).hexdigest()


def compile_bounds(raw, labels, windows):
    check(len(raw) == 94 and load("order_base") == source(raw, "order")[0])
    series = observations(raw, "all", 102)
    check(
        "scale" not in series
        or not any(t[-1] is True for g in series["series"].values() for t in g.values())
    )
    rows = compile_rows(series)
    check(len(rows) == 102)
    index = {r[-1]: r for r in rows}
    check(len(index) == len(rows))
    ref = index["r009"][4]
    out = []
    selected = set()
    for label, r in zip(labels, windows, strict=True):
        t, l, h, a, b, g, k = index[label]
        check(t == (l + h) / 2)
        s = r[3]
        value = (a if s > 0 else b) - ref
        step = 10 if g == "Sr1" and k not in PRIOR else 1000
        # Move every additional early contrast outwards to a tenth.
        weak = s * Q(floor(step * value * s), step)
        check(s * weak <= s * value)
        out.append(Row(t - 58280, (h - l) / 2, weak, s, g).record())
        selected.add(label)
    check(out == windows)
    return {
        "archive": SOURCE,
        "sha256": HASH,
        "records": 102,
        "gate": 2,
        "windows": len(selected),
        "conditions": len(out),
        "contrast_sha256": digest(out),
    }


def audit(raw):
    return compile_bounds(raw, LABELS, WINDOWS)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    p.add_argument("--compare", action="store_true")
    a = p.parse_args()
    z = lab.encode(audit(select(read(a.archive), multiple=1)))
    if a.compare:
        check(z == (OUT / "source.json").read_text())
        print("SOURCE_CHECKED")
    lab.write_file(a.folder / "source.json", z)
