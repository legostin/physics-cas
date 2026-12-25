"""Round simulated readings without disclosing their generating parameters to the inverse."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from .campaign_inputs import write
from .orbit_inputs import inputs as original


def rounded(value, places):
    u = 10**places
    n = round(Q(value) * u)
    return [str(Q(2 * n + i, 2 * u)) for i in (-1, 1)]


def three(a, b, c):
    obs = {
        k: {"source": k.upper(), "response": {"x": "1"}, "band": list(map(str, v))}
        for k, v in zip("abc", (a, b, c), strict=True)
    }
    return {
        "coupled": {
            "table": {
                "channels": ["x", "y"],
                "observations": obs,
                "targets": {"clock": {"source": "A", "response": {"y": "1"}}},
            },
            "sources": {
                s: {"charge": {"x": str(int(s == "B")), "y": str(int(s == "C"))}} for s in "ABC"
            },
        },
        "bands": {},
    }


def inputs():
    cfg = original()
    y = cfg["exact3"]["exact"]

    def bands(src, places):
        return {"bands": {k: rounded(v, places) for k, v in src.items()}}

    return {
        "toy": three(("1.9", "2.1"), ("2.9", "3.1"), ("4.9", "5.1")),
        "missing": three((0, 0), (1, 1), (2, 2)),
        "blind": three((-1, 1), (-1, 1), (-1, 1)),
        "impossible": three((2, 2), (1, 1), (5, 5)),
        "published": {"bands": {}},
        "normal": bands(cfg["control3"]["exact"], 8),
        "coarse": bands(y, 6),
        "survey": bands(y, 8),
        "six": bands(cfg["exact2"]["exact"], 8),
        "plan": {"repeat": {"target": "optical", "errors": dict.fromkeys(y, "0.000000000005")}},
        "all": bands(y, 11),
        "chosen": {"narrow": {"Ti_TA6V": rounded(y["Ti_TA6V"], 11)}},
        "lab": {"narrow": {"labTi": rounded(y["labTi"], 11)}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=Path, required=True)
    target = parser.parse_args().write
    target.mkdir(parents=True, exist_ok=True)
    data = inputs()
    write(target, lambda: data)
    for name in data:
        out = target / (name + ".toml")
        out.write_text(out.read_text().rstrip() + "\n")
