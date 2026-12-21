"""An independent 2D vertex check for the free-fall design calculation."""

import argparse
import tomllib
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

from physics_cas.lab import encode, write_file
from physics_cas.synthesis import synthesize

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "reports/synth/sensitivity.json"


def vertices(rows):
    """Maximize the difference of electromagnetic coefficients over strips."""
    values = []
    for (a, b, u), (c, d, v) in combinations(rows, 2):
        determinant = a * d - b * c
        if not determinant:
            continue
        for r, s in product((u, -u), (v, -v)):
            x, y = (d * r - b * s) / determinant, (a * s - c * r) / determinant
            if all(abs(m * x + n * y) <= limit for m, n, limit in rows):
                values.append(y)
    if not values:
        raise ArithmeticError("No admissible vertex")
    return max(values)


def contrast(levels, a, b):
    return tuple(Q(levels[a][k]) - Q(levels[b][k]) for k in ("Qm", "Qe"))


def validate(report):
    """Check the full common-error envelope using a second calculation.

    The two data rows are independent, so every admissible difference d
    is realized by the common center ± d/2. Each future row gives a third
    strip. The maximum width for each probe is concave in the future error.
    """
    levels = report["input"]["levels"]
    candidates = {f"{a}-{b}": contrast(levels, a, b) for a, b in combinations(sorted(levels), 2)}
    if len(candidates) != 45:
        raise ArithmeticError("Expected all 45 contrasts")
    first, second = report["input"]["observation"]

    def observation(row):
        if "pair" in row:
            q = contrast(levels, *row["pair"])
        else:
            q = tuple(Q(row["at"][k]) for k in ("Qm", "Qe"))
        lo, hi = map(Q, row["interval"])
        return (*q, hi - lo)

    base = [observation(first), observation(second)]
    (a, b, _), (c, d, _) = base
    if a * d - b * c == 0:
        raise ArithmeticError("The two initial strips must be independent")

    def widths(t):
        return {name: vertices([*base, (*row, 2 * t)]) for name, row in candidates.items()}

    plan = report["minimax"]
    prior = vertices(base)
    measured = widths(Q(report["input"]["pair_scan"]["tolerance"]))
    if prior != Q(plan["initial_width"]) or measured != {
        k: Q(v["worst_width"]) for k, v in plan["probes"].items()
    }:
        raise ArithmeticError("Vertex calculation disagrees with fixed-error widths")
    frontier = plan["common_error_frontier"]
    previous = Q(0)
    for segment in frontier:
        left = Q(segment["from"])
        right = Q(segment["to"]) if segment["to"] is not None else None
        slope, intercept = Q(segment["slope"]), Q(segment["intercept"])
        if left != previous or (right is not None and right <= left):
            raise ArithmeticError("Gap in the error range")
        for t in [left, (left + right) / 2 if right is not None else left + 1]:
            by_name = widths(t)
            winners = sorted(k for k, v in by_name.items() if v == min(by_name.values()))
            key = "best_at_start" if t == left else "best_inside"
            if min(by_name.values()) != slope * t + intercept or winners != segment[key]:
                raise ArithmeticError("Vertex calculation disagrees with the lower envelope")
        # Endpoints bound every concave width from below throughout the
        # segment. Exhibit an affine upper bound for each winning material.
        for name in segment["best_inside"]:
            p, q = candidates[name]
            possible = {(Q(0), prior)}
            for m, n, span in base:
                determinant = abs(m * q - n * p)
                if determinant:
                    possible.add((2 * abs(m) / determinant, abs(p) * span / determinant))
            if (slope, intercept) not in possible:
                raise ArithmeticError("No independent affine upper bound")
        previous = right
    if (
        previous is not None
        or Q(frontier[-1]["slope"]) != 0
        or Q(frontier[-1]["intercept"]) != prior
    ):
        raise ArithmeticError("Expected the entire high-error plateau")
    return {
        "initial_width": str(prior),
        "common_error_frontier": frontier,
        "best_finite": plan["best_finite"],
        "fixed_widths": {k: str(v) for k, v in measured.items()},
    }


def calculate():
    data = tomllib.loads((ROOT / "examples/synth/free_fall.toml").read_text(encoding="utf-8"))
    primary = validate(synthesize(data).report)
    obs = data["observation"][0]
    del obs["at"]
    obs["pair"] = ["Ti", "Pt"]
    alternative = validate(synthesize(data).report)
    return {"alloy_contrast": primary, "elemental_approximation": alternative}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--json", type=Path)
    args = parser.parse_args()
    result = encode(calculate())
    if args.check:
        if result != REFERENCE.read_text(encoding="utf-8"):
            raise SystemExit("Sensitivity report mismatch")
    else:
        if args.json.suffix != ".json":
            parser.error("Expected a JSON path")
        write_file(args.json, result)
    print("Checked 45 material pairs under two charge calibrations")


if __name__ == "__main__":
    main()
