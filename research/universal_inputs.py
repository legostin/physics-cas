"""Study 030. Convert two SPARC tables to grouped acceleration measurements."""

import argparse
import hashlib
import json
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial, floor
from pathlib import Path
from urllib.error import URLError
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "examples/universal/rotation.toml"
DIGEST = {
    "SPARC": "5aa0501f6b0d881fa579030e315e7b5b6ef561a5bd3a07472f9929c7e5728243",
    "MassModels": "9108994b12cc401b94a1768beca61c53ec354779385c9c9cc571049f3043244c",
}


def rows(name, start, local):
    if local:
        source = (local / f"{name}.mrt").read_bytes()
    else:
        url = f"https://astroweb.case.edu/SPARC/{name}_Lelli2016c.mrt"
        try:
            with urlopen(url, timeout=30) as f:
                source = f.read()
        except URLError:
            # Some Python distributions do not use the system trust store.
            source = subprocess.check_output(
                ["curl", "-q", "-fsSL", "--proto", "=https", "--max-time", "60", url]
            )
    if hashlib.sha256(source).hexdigest() != DIGEST[name]:
        raise ValueError("Изменилась исходная таблица SPARC")
    return [line.split() for line in source.decode("ascii").splitlines()[start:]]


@lru_cache(None)
def sine(degrees):
    # 0 < degrees ≤ 90. pi is enclosed between the indicated decimals.
    if degrees == 90:
        return Q(1), Q(1)
    if not 0 < degrees < 90:
        raise ValueError("Проверьте угол")
    x = degrees * Q("3.14159265358979323846") / 180
    lower = sum((-1) ** i * x ** (2 * i + 1) / factorial(2 * i + 1) for i in range(12))
    # Next Taylor term and a Lipschitz bound for the argument.
    return lower, lower + x**25 / factorial(25) + Q(1, 10**20)


def calibration(g, outer=False):
    distance, err, angle, inc = map(Q, (g[2], g[3], g[5], g[6]))
    a, b = sine(angle)
    low, low2 = sine(angle - inc)
    high, high2 = sine(min(Q(90), angle + inc))
    unit = 10**8
    if outer:
        l = floor(unit * distance / (distance + err) * (a / high2) ** 2)
        h = ceil(unit * distance / (distance - err) * (b / low) ** 2)
    else:
        l = ceil(unit * distance / (distance + err) * (b / high) ** 2)
        h = floor(unit * distance / (distance - err) * (a / low2) ** 2)
        outside = calibration(g, outer=True)
        if l - 1 > unit * Q(outside[0]) or h + 1 < unit * Q(outside[1]):
            raise ValueError("Одного шага для внешней оценки недостаточно")
    return [str(Q(l, unit)), str(Q(h, unit))]


def compile_data(local=None, outer=False):
    galaxies = {r[0]: r for r in rows("SPARC", 98, local)}
    groups = defaultdict(list)
    total = 0
    for j, line in enumerate(rows("MassModels", 25, local), 1):
        name = line[0]
        g = galaxies[name]
        if int(g[17]) == 3 or Q(g[5]) < 30:
            continue
        distance, r, v, e, gas, disk, bulge = map(Q, line[1:8])
        if distance != Q(g[2]) or r <= 0 or v <= 0 or e < 0:
            raise ValueError(f"Проверьте строку {j}")
        total += 1
        if e * 10 >= v:
            continue
        baryons = gas * abs(gas) + disk * abs(disk) / 2 + Q(7, 10) * bulge * abs(bulge)
        if baryons <= 0:
            raise ValueError("Неположительное барионное ускорение")
        # Both axes are in (km/s)^2/kpc.
        groups[name].append(
            [f"r{j}", str(baryons / r), [str((v - e) ** 2 / r), str((v + e) ** 2 / r)]]
        )
    counts = Counter()
    text = [
        "# SPARC 2016, both accelerations in (km/s)^2/kpc.",
        'variables = ["gbar","gobs"]',
        "units = [[1,-2],[1,-2]]",
        "power = 6",
        "transition = 6",
        "order = 4",
        'factor = "5/4"',
        'shapes = ["monotone","bounded","baseline"]',
    ]
    for name, points in sorted(groups.items()):
        if len(points) < 5:
            continue
        g = galaxies[name]
        method = int(g[4])
        counts[method] += 1
        part = "train" if method in (2, 3, 5) else "test"
        text.extend(
            [
                "",
                "[[system]]",
                f'name = "{name}"',
                f'part = "{part}"',
                f'calibration = ["1", {json.dumps(calibration(g, outer))}]',
                f"# Distance method {method}. Row labels count from the first mass-model datum.",
                "rows = [",
                *("  " + json.dumps(r) + "," for r in points),
                "]",
            ]
        )
    print(
        "After Q, inclination / velocity / minimum size",
        total,
        sum(map(len, groups.values())),
        sum(len(v) for v in groups.values() if len(v) >= 5),
        "by method",
        dict(sorted(counts.items())),
    )
    return "\n".join(text) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--local", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = compile_data(args.local)
    if args.write:
        TABLE.write_text(result)
    if TABLE.read_text() != result:
        raise ValueError("Обработанные данные расходятся с исходными таблицами")
