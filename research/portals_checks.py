"""Study 024. Independent eigenmodes, shell integrals and hidden-parameter test."""

import argparse
import tomllib
from pathlib import Path

from mpmath import mp

from physics_cas import exchange, portal_audit
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from research.transfer_checks import response, val

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/portals"
CASES = ("cubic", "cap", "chen", "blind")
LEMMAS = tuple("Portals." + s for s in ("polar", "weights", "row", "bridge"))


def check(ok):
    if not ok:
        raise ArithmeticError("Не прошла независимая проверка исследования 024")


def experiment(name):
    if name not in CASES:
        raise ValueError(name)
    return tomllib.loads((EXAMPLES / (name + ".toml")).read_text())


def modes(device, a, b, w):
    # The two unit eigenvectors of H are (3,4)/5 and (4,-3)/5.
    # Work entirely in that basis, with no calls to the spectrum solver.
    length = (mp.mpf(500), mp.mpf(30), mp.mpf(150))
    channels = (
        lambda n: (3 * a + 4 * b * n) / 5,
        lambda n: (4 * a - 3 * b * n) / 5,
        lambda n: w * n / 3,
    )
    return [
        (l, s * response(device, l, mp.mpf(0), c, force=device["kind"] == "force"))
        for l, s, c in zip(length, (1, 1, -1), channels, strict=True)
    ]


def signal(lines, x):
    return mp.fsum(u * mp.exp(-x / l) for l, u in lines)


def synthetic():
    """Generate observations only. No optimizer, inverse variables or branch hints."""
    with mp.workdps(90):
        devices = experiment("chen")["portals"]["experiments"]
        samples = []
        for device, positions, gain, constant, slope, noise in zip(
            devices,
            ((162, 180, 210, 300, 450, 600, 746), (200, 250, 300, 350, 400, 500, 650, 800, 1000)),
            ("1", "-7/10"),
            ("3", "-23/10"),
            ("0", "3/5"),
            ("0.00001", "0.001"),
            strict=True,
        ):
            lines = modes(device, 2, -3, 1)

            def point(
                x, lines=lines, gain=gain, constant=constant, slope=slope, positions=positions
            ):
                t = mp.mpf(x - positions[0]) / (positions[-1] - positions[0])
                return 10**14 * val(gain) * signal(lines, x) + val(constant) + val(slope) * t

            samples.append([[str(x), mp.nstr(point(x), 14), noise] for x in positions])
        return samples


def matched(report):
    """Substitute a common action into each original band in native units."""
    data = report["input"]
    records = report["portals"]["branches"]
    examples = [v for v in records.values() if "prediction" in v]
    check(len(examples) == 1)
    branch = examples[0]
    a, b, w = branch["integer"]["coefficients"]
    fit = branch["prediction"]
    scale = val(fit["strength"])
    results = []
    for j, (device, curve) in enumerate(
        zip(data["portals"]["experiments"], fit["curves"], strict=True)
    ):
        lines = modes(device, a, b, w)
        x0, x1 = [val(device["samples"][k][0]) for k in (0, -1)]
        if j == 0:
            drop = scale * (signal(lines[:2], x0) - signal(lines[:2], x1))
            inside(drop, fit["scalar_drop"])
            check(drop >= val(data["portals"]["target"]))
        g = val(curve["gain"])
        check(abs(g) >= val(device.get("min_abs_gain", "1")))
        if "max_abs_gain" in device:
            check(abs(g) <= val(device["max_abs_gain"]))
        poly = list(map(val, curve["polynomial"]))
        spans = []
        margins = []
        for row, entry in zip(device["samples"], curve["samples"], strict=True):
            x, y, s = map(val, row)
            e = s * val(device.get("spread", "1")) + val(device.get("padding", "0"))
            background = mp.polyval(list(reversed(poly)), (x - x0) / (x1 - x0))
            value = g * scale * signal(lines, x)
            inside(value, entry["signal"])
            inside(value + background, entry["reading"])
            spans.append(abs(background - poly[0]))
            margins.append(e - abs(value + background - y))
        check(min(margins) > 0)
        results.append(
            {
                "gain": str(curve["gain"]),
                "min_margin": digits(min(margins)),
                "drift": digits(max(spans)),
                "first_signal": digits(g * scale * signal(lines, x0)),
            }
        )
    return {"coefficients": [a, b, w], "drop": digits(drop), "experiments": results}


def digits(x):
    return mp.nstr(x, 16)


def inside(x, pair):
    check(val(pair[0]) <= x <= val(pair[1]))


def check_projection(data, tasks):
    """Compare every matrix entry against the explicit mixed eigenvectors."""
    devices = data["portals"]["experiments"]
    check(data["portals"]["strength_unit"] == "10^7 * 10^7")
    strength = mp.mpf(10) ** 14
    probes = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)]
    for j, device in enumerate(devices):
        shift = 2 * sum(len(d["samples"]) for d in devices[:j])
        modes_by_probe = [modes(device, *v) for v in probes]
        for i, row in enumerate(device["samples"]):
            x = val(row[0])
            a, b, both, w = (strength * signal(z, x) for z in modes_by_probe)
            for key, problem in tasks.items():
                orient = int(key.split(",")[j])
                for side in range(2):
                    k = shift + 2 * i + side
                    multiplier = orient * (-1) ** side
                    for pair, num in [((0, 0), a), ((0, 1), (both - a - b) / 2), ((1, 1), b)]:
                        inside(multiplier * num, problem.scalar[pair][k])
                    inside(multiplier * w, problem.vector[k])


def controls(reports):
    from physics_cas.portals import compile_model

    previous = tomllib.loads((EXAMPLES.parent / "transfer/chen.toml").read_text())
    result = {}
    with mp.workdps(100):
        for name, report in reports.items():
            data = report["input"]
            devices = data["portals"]["experiments"]
            if name != "blind":
                check(devices[0]["samples"] == previous["mixtures"]["samples"])
                check(devices[1]["samples"] == previous["transfer"]["test"]["samples"])
            else:
                check([d["samples"] for d in devices] == synthetic())
            _, tasks, _, _ = compile_model(data)
            check_projection(data, tasks)
            cases = report["portals"]["branches"]
            if name in ("cubic", "cap"):
                check(all(z["status"] == "EXCLUDED" for z in cases.values()))
                result[name] = {"excluded": sorted(cases)}
                continue
            entry = matched(report)
            result[name] = entry
            if name == "blind":
                check(entry["coefficients"] == [2, -3, 1])
                check(abs(val(entry["experiments"][1]["gain"]) + val("7/10")) < val("0.000001"))
            else:
                check(entry["coefficients"] == [43, -57, 6])
                check(cases["1,-1"]["status"] == "EXCLUDED")
                full = cases["1,1"]
                check(full["status"] == "BRACKETED" and len(full["inner"]) == 1)
                entry["outer"] = [digits(val(z)) for z in full["outer"]]
                entry["inner"] = [digits(val(z)) for z in full["inner"][0]]
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reports = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        reports[name] = run.report
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        check(encode(portal_audit.audit(path)) == encode(run.report))
        src = run.certificate()
        if args.verify:
            verify(
                src + "".join(f"#print axioms {n}\n" for n in LEMMAS), theorem=THEOREM, also=LEMMAS
            )
        write_file(args.output / f"{name}.lean", src)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
