"""Transform the two published SPARC tables to dimensionless integer intervals."""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from urllib.request import urlopen

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "research" / "data"
BASE = "https://astroweb.case.edu/SPARC/"
TABLES = {
    "RARbins": "d543cab7b720a4f14152ccc8158f7823072ce65a9c5b403d7c401b3f039a79d7",
    "RAR": "24aa7059dab7fa44787f7c11191052489899819370f6508621674769f3b72833",
}
ERROR = Q("1.01158")
S = 10**10


def load(key, local):
    if local is not None:
        content = (local / f"{key}.mrt").read_bytes()
    else:
        with urlopen(BASE + key + ".mrt", timeout=30) as response:
            content = response.read()
    if hashlib.sha256(content).hexdigest() != TABLES[key]:
        raise ValueError("Проверьте версию таблицы SPARC")
    return [line.split() for line in content.decode("ascii").splitlines()[13:]]


def ticks(v):
    a = Q(v) * 100
    if a.denominator != 1:
        raise ValueError("Неожиданная точность таблицы")
    return int(a)


@lru_cache(None)
def bracket(t):
    # 10^(t/200) in units of 10^-10 m/s^2, rounded to the grid 1/S.
    v, exact = sp.integer_nthroot(10 ** (2000 + t), 200)
    return Q(v, S), Q(v + int(not exact), S)


def center(t):
    left, right = bracket(t)
    v = (left + right) / 2
    if v / ERROR > bracket(t - 1)[0] or v * ERROR < bracket(t + 1)[1]:
        raise ValueError("Защита округления недостаточна")
    return v


def source(rows):
    train, pool = [], []
    for i, (x, y, _, _) in enumerate(rows):
        u, v = center(2 * (1000 + ticks(x))), center(2 * (1000 + ticks(y)))
        row = [f"b{i + 1:02}", [str(u / ERROR), str(u * ERROR)]]
        if i % 2:
            train.append([*row, [str(v / ERROR), str(v * ERROR)]])
        else:
            pool.append([*row, str(v)])
    data = {
        "variables": ["gbar", "gobs"],
        "units": [[1, -2], [1, -2]],
        "power": 6,
        "transition": 6,
        "order": 4,
        "factor": "27/25",
        "error": str(ERROR),
        "bits": 19,
        "train": train,
        "pool": pool,
        "probes": [["below", "1/100"], ["deep", "1/1000"], ["middle", "1"], ["high", "100"]],
    }
    lines = ["# Lelli et al. 2017, SPARC RARbins.mrt. Unit 10^-10 m/s^2."]
    for k, v in data.items():
        if k in ("train", "pool", "probes"):
            lines.extend([k + " = [", *("  " + json.dumps(row) + "," for row in v), "]"])
        else:
            lines.append(k + " = " + json.dumps(v))
    return "\n".join(lines) + "\n"


def raw(rows):
    # Sort to discard source order. Multiplicities matter for consensus.
    out = []
    for x, dx, y, dy in rows:
        a, b = 1000 + ticks(x), 1000 + ticks(y)
        u, v = ticks(dx), ticks(dy)
        out.append((a - u, a + u, b - v, b + v))
    return "\n".join(" ".join(map(str, row)) for row in sorted(out)) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for key, fn, path in [
        ("RARbins", source, ROOT / "examples/scaling/galaxies.toml"),
        ("RAR", raw, DATA / "sparc_bounds.txt"),
    ]:
        rows = load(key, args.local)
        result = fn(rows)
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(result)
        if path.read_text() != result:
            raise ValueError("Вход расходится с публикацией")
        print(key, len(rows), sum(int(row[-1]) for row in rows) if key == "RARbins" else "")


if __name__ == "__main__":
    main()
