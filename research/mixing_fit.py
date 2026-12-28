"""Optional search on the original archive. Save only a fully checked trajectory."""

import argparse
from pathlib import Path

from physics_cas import lab
from physics_cas.mixing_fit import fit

from .inputs_toml import section
from .mixing_inputs import addition, readings, trial
from .tone_source import read, select

BOUNDS = {
    "reference": 58280,
    "usage": "0.99995",
    "slow": [5700, 7600],
    "fast": [55, 160],
    "share": ["0.2", "0.8"],
    "phase1": ["-0.93", "0.93"],
    "phase2": [-1, 1],
    "diagonal": ["-0.9", "0.9"],
    "drift": ["-0.08", "0.16"],
}


def search(archive, seed):
    data = readings(select(read(archive), multiple=1), 2, "both")
    data["series"].update(addition()["data"]["series"])
    return fit(data, trial("a")["law"], BOUNDS, seed)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--seed", type=int, default=1)
    args = p.parse_args()
    if args.output.suffix != ".toml" or args.archive.resolve() == args.output.resolve():
        p.error("Укажите отдельный выходной файл .toml")
    candidate = search(args.archive, args.seed)
    if not candidate:
        p.error("При этом старте не найдено решения для всех окон")
    lab.write_file(args.output, section(candidate) + "\n")
    print("ALL_WINDOWS_CHECKED")
