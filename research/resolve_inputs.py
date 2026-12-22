"""From the metric recovered in 032 and published EP amplitudes to local channels."""

import argparse
import json
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import repair
from physics_cas.expressions import Expressions, symbols
from physics_cas.resolve_models import check
from physics_cas.resolve_shell import expand

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/resolve"


def spec(name):
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text())


def shell_check():
    r = repair.replay(ROOT / "reports/repair/orbits.json")
    check(r["metric"]["compatible"])
    names = symbols(["u", "M", "Q"])
    f = Expressions(names).parse(r["metric"]["candidate"])
    s = spec("shell")
    u = Q(s["shell"]["u"])
    H = Q(f.subs(dict(zip(names, (u, 1, 1), strict=True))))
    check(H == Q(16, 25))
    factors = {"A": Q(1), "B": Q(81, 80), "light": Q(0)}
    future = {}
    for label, kind, (e, b), y, _ in s["data"] + s["probes"]:
        # The old solution has A=H. Evaluate the angular mass-shell constraint.
        slope = H * (Q(e) / H - u**2 - Q(b) * factors[kind])
        if kind == "light":
            future[label] = slope
        else:
            check(Q(y) == slope)
    return future


def uncertain(name):
    raw = (ROOT / "examples/repair" / f"{name}.toml").read_text()
    lines = []
    hidden = False
    for line in raw.splitlines():
        if line == 'part = "test"':
            hidden = True
        if line.startswith('  ["r'):
            row = json.loads(line.strip().rstrip(","))
            row[-1] = "0.00000001"
            if hidden:
                row[-2] = "?"
            line = "  " + json.dumps(row) + ","
        lines.append(line)
    return "\n".join(lines) + "\n"


def lunar_check():
    # Earth minus Moon in 10^-13. G=(gamma-1) in units of 10^-4.
    s = spec("lunar")
    data = {"llr": (-21, 24, 100), "uw": (10, 14, 10), "cassini": (21, 23, 100)}
    check(len(s["data"]) == len(data))
    for name, _, _, y, w in s["data"]:
        a, b, c = data[name]
        check((Q(y), Q(w)) == (Q(a, c), Q(b, c)))
    check(Q(445, 10**12) * 10**9 == Q(445, 1000))


def drift():
    d = expand(spec("shell"))
    d["parameters"].append("Z")
    d["nuisance"].append("Z")
    d["channels"]["light"] += "+Z"
    d["channels"]["zero"] = "Z"
    d["effects"] = {"composition": d["effects"]["composition"]}
    d["probes"].append(["calibration", "zero", ["0", "0"], "0.00005", 1])
    d["budget"] = 3
    return d


def mismatch():
    d = spec("lunar")
    d["parameters"].append("X")
    d["nuisance"].append("X")
    d["channels"]["moon"] += "+X"
    d["channels"]["offset"] = "X"
    return d


def serialize(s):
    text = "# Derived by research/resolve_inputs.py. See research/033-resolve.md.\n"
    for k, v in s.items():
        if isinstance(v, dict):
            continue
        if k in ("data", "probes"):
            text += k + " = [\n" + "".join("  " + json.dumps(row) + ",\n" for row in v) + "]\n"
        else:
            text += k + " = " + json.dumps(v) + "\n"
    for k in ("channels", "effects"):
        text += f"\n[{k}]\n"
        for key, value in s[k].items():
            text += key + " = " + json.dumps(value) + "\n"
    return text


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    shell_check()
    lunar_check()
    for name, model in (("drift", drift()), ("mismatch", mismatch())):
        text = serialize(model)
        path = EXAMPLES / f"{name}.toml"
        if args.write:
            path.write_text(text)
        check(path.read_text() == text and spec(name) == model)

    for name in ("orbits", "broken"):
        path = EXAMPLES / f"{name}.toml"
        text = uncertain(name)
        if args.write:
            path.write_text(text)
        check(path.read_text() == text)
