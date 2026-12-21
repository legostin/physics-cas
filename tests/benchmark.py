"""Warm median for discover() alone. Run as uv run --locked python -m tests.benchmark."""

from dataclasses import replace
from pathlib import Path
from statistics import median
from timeit import repeat

from physics_cas.discover import discover
from physics_cas.model import read_model

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def main():
    print("model,degree,columns,nullity,median_ms")
    for name, degree in (
        ("central", 4),
        ("anisotropic", 4),
        ("central", 6),
        ("duffing", 8),
        ("kepler", 3),
        ("fields", 3),
    ):
        case = replace(read_model(EXAMPLES / f"{name}.toml"), degree=degree)
        warm = discover(case)
        samples = repeat(lambda model=case: discover(model), number=1, repeat=5)
        print(f"{name},{degree},{warm.monomials},{warm.nullity},{1000 * median(samples):.2f}")


if __name__ == "__main__":
    main()
