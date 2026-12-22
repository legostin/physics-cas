"""Study 034. Rebuild normalized circular mass observations with source row IDs."""

import argparse
import json
import tomllib
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.profile_models import check

from .universal_inputs import ROOT, calibration, rows

DATA = ROOT / "research/data/profile.txt"
EXAMPLES = ROOT / "examples/profile"


def compile_data(local):
    galaxies = {g[0]: g for g in rows("SPARC", 98, local)}
    groups = defaultdict(list)
    for i, row in enumerate(rows("MassModels", 25, local), 1):
        name = row[0]
        g = galaxies[name]
        if int(g[17]) == 3 or Q(g[5]) < 30:
            continue
        d, r, v, e, *sources = map(Q, row[1:8])
        check(d == Q(g[2]) and min(r, v) > 0 and e >= 0)
        if 10 * e >= v:
            continue
        groups[name].append(
            (
                r,
                i,
                r * (v - e) ** 2,
                r * (v + e) ** 2,
                r * v * v,
                *(r * x * abs(x) for x in sources),
            )
        )
    archive = tomllib.loads((ROOT / "examples/universal/rotation.toml").read_text())
    old = {s["name"]: s for s in archive["system"]}
    check(set(old) == {k for k, v in groups.items() if len(v) >= 5})
    text = ["# SPARC 2016. R, row ID, R(V-e)^2, R(V+e)^2, RV^2, RV_i|V_i| for gas, disk and bulge."]
    for name in sorted(old):
        g = galaxies[name]
        source = old[name]
        check(calibration(g) == source["calibration"][1])
        by_id = {row[0]: row[1:] for row in source["rows"]}
        text.append("@ " + " ".join((name, *calibration(g, True))))
        for row in sorted(groups[name]):
            r, i, l, h, _, gas, disk, bulge = row
            x, bands = by_id[f"r{i}"]
            check([l, h] == [Q(v) * r * r for v in bands])
            check(gas + disk / 2 + 7 * bulge / 10 == Q(x) * r * r)
            text.append(" ".join(map(str, row)))
    return "\n".join(text) + "\n"


def catalog():
    result = {}
    for line in DATA.read_text().splitlines():
        if line.startswith("#"):
            continue
        if line.startswith("@"):
            _, name, a, b = line.split()
            entries = []
            result[name] = (Q(a), Q(b), entries)
        else:
            r, i, *nums = line.split()
            entries.append((Q(r), f"r{i}", *map(Q, nums)))
    return result


def galaxy(
    group,
    *,
    fixed=False,
    inner=False,
    nominal=False,
    hidden=False,
    extra="0",
    shape=None,
    radial=Q(0),
):
    a, b, rows = group
    if inner:
        a += Q(1, 10**8)
        b -= Q(1, 10**8)
    g, h = (Q(1), Q(1)) if nominal else (1 / b, 1 / a)
    bounds = {"gas": [str(g), str(h)]}
    limits = []
    data = []
    tests = []
    for key, low, high in [("disk", Q("0.3"), Q("0.8")), ("bulge", Q("0.5"), Q(1))]:
        if not fixed and (key == "disk" or any(t[-1] for t in rows)):
            bounds[key] = [str(low * g), str(high * h)]
            limits.extend(
                [[{"gas": str(low), key: "-1"}, "0"], [{key: "1", "gas": str(-high)}, "0"]]
            )
    x = sorted({r[0] for r in rows})[1]
    for r, label, l, u, w, gas, disk, bulge in rows:
        coeff = {"gas": str(gas)}
        if fixed:
            coeff["gas"] = str(gas + disk / 2 + 7 * bulge / 10)
        else:
            coeff["disk"] = str(disk)
            if "bulge" in bounds:
                coeff["bulge"] = str(bulge)
        table = tests if hidden and r == x else data
        if radial:
            check(0 < radial < 1 and not hidden)
            a, b = 1 - radial, 1 + radial
            table.append(
                [
                    label,
                    [str(a * r), str(b * r)],
                    [str(a * l), str(b * u)],
                    "0",
                    {k: str(a * Q(v)) for k, v in coeff.items()},
                    {k: str(b * Q(v)) for k, v in coeff.items()},
                ]
            )
        else:
            table.append([label, str(r), list(map(str, (l, u))), str(w), coeff])
    return {
        "shapes": shape or ["zero", 1, 2, 3, "rising"],
        "bounds": bounds,
        "limits": limits,
        "extra": extra,
        "data": data,
        "tests": tests,
    }


def serialize(model, header):
    def atom(x):
        if isinstance(x, dict):
            return "{" + ", ".join(k + "=" + atom(v) for k, v in x.items()) + "}"
        if isinstance(x, list):
            return "[" + ", ".join(map(atom, x)) + "]"
        return json.dumps(x)

    lines = ["# " + header, "# Rebuild with python -m research.profile_examples --write."]
    for name, value in model.items():
        if name in ("data", "tests", "limits"):
            lines.append(name + " = [")
            lines.extend("  " + atom(row) + "," for row in value)
            lines.append("]")
        else:
            lines.append(name + " = " + atom(value))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--local", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = compile_data(args.local)
    if args.write:
        DATA.write_text(raw)
    check(DATA.read_text() == raw)
