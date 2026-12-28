"""Regenerate one-sided limits from the source clock archive."""

import argparse
from pathlib import Path

from physics_cas import lab
from physics_cas.casimir_shells import check

from .drift_source import compile_bounds
from .phase_inputs import LABELS, OUT, WINDOWS
from .tone_source import read, select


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
