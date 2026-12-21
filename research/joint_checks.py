"""Reproduce study 012 and cross-check bounds without fitting the held-out metric."""

import argparse
from pathlib import Path

from sympy import Rational as Q
from sympy import Symbol

from physics_cas import measure
from physics_cas.bands import Band, Region, dot, unit
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.measure_lean import THEOREM
from physics_cas.measure_models import radial
from physics_cas.validated import Interval, integrate
from research.measure_checks import exterior, require

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/joint"


def synthetic(data, linear):
    probes = data["probes"]
    radii = [Q(p["at"]) for p in probes.values()]
    if linear:
        scene = data["scenes"]["exterior"] | {"slope": "7/20"}
        # A polynomial action and the interval-only integrator, with no free parameters.
        setup = radial(4, {"action": {"gauge": "4-4*phi"}}, scene)
        values, _ = integrate(*setup, radii, step=Q(1, 40), order=11)
    else:
        values = dict(exterior(Q(n, 100)) for n in (51, 52))
    observed = {}
    for k, p in probes.items():
        x = values[Q(p["at"])][p["channel"]]
        low, high = x.rational() if linear else (x, x)
        y = Q(round((low + high) * 500000), 1000000)
        require(y - Q(p["error"]) <= low <= high <= y + Q(p["error"]), k)
        observed[k] = str(y)
    return observed


def inside(report, point):
    """Check the true parameter tuple in one joint region, not just in each projection."""
    data = report["input"]
    for cell in report["cells"]:
        if not all(Q(lo) <= x <= Q(hi) for (lo, hi), x in zip(cell["box"], point, strict=True)):
            continue
        if cell["reason"]:
            continue
        for key, y in data["observed"].items():
            c, row, e = cell["signals"][key]
            offset = Q(c) + dot(tuple(map(Q, row)), point)
            if abs(offset - Q(y)) + Q(e) > Q(data["probes"][key]["error"]):
                break
        else:
            return
    raise ArithmeticError(f"No inner cell for {point}")


def replay_witness(run, key, readings, witness):
    """Substitute both endpoints in the original equations with a different time step."""
    d = run.report["input"]
    for p in witness["points"]:
        a, u = map(Q, p["values"])
        scene = d["scenes"]["exterior"] | {"slope": "0"}
        law = {
            "flow": {
                "initial": {"g": "4"},
                "derivative": {"g": "-a*g"},
                "energy": "0",
                "gauge": "g",
            }
        }
        system, r, state = radial(4, law, scene, Symbol("a"))
        # The LP witnesses can have hundreds of digits. Keep them exact in memory.
        state = (state[0], Interval.point(u), *state[2:])
        values, _ = integrate(
            system,
            r,
            (*state, Interval.point(a)),
            [run.probes[k].at for k in readings],
            step=Q(1, 40),
            order=11,
        )
        for k, y in readings.items():
            probe = run.probes[k]
            lo, hi = values[probe.at][probe.channel].rational()
            require(y - probe.error <= lo <= hi <= y + probe.error, (key, k, y, lo, hi))


def cross_plan(run):
    """Closed rectangle pairs as an independent check on the sweep."""
    report = run.report
    info = report["recommendation"]
    results = {}
    for key, v in info["bounds"].items():
        rectangles = [(*map(Q, x), *map(Q, y)) for x, y in v["boxes"]]
        width = max(
            b - a for a, _, l, h in rectangles for _, b, u, w in rectangles if u <= h and l <= w
        )
        require(width == Q(v["upper"]), key)
        lower = v["shared"]
        replay_witness(run, key, run.observed | {key: Q(lower["reading"])}, lower)
        results[key] = [v["lower"], v["upper"]]
    require(info["minimax_certified"], info["next"])
    return results


def freefall(run):
    """Independent exact elimination of the source ratio and the two terrestrial strips."""
    earth = [
        Band((Q("-3.30"), Q("-1.90")), Q("-9.1"), Q("6.1")),
        Band((Q("-7.12"), Q("-1.546")), -330, 390),
    ]
    solar = (Q("-5.13"), Q("-0.986"))
    signal = Region(2, earth).project(solar)
    limit = 210 / signal.hi.value
    require(limit == Q(126393000, 181473929), "threshold")
    result = {}
    for ratio in map(Q, ("0", "1/2", "3/4", "1", "5/4")):
        rows = earth + ([Band(solar, -210 / ratio, 210 / ratio)] if ratio else [])
        region = Region(2, rows)
        result[str(ratio)] = {}
        for idx, name in enumerate(("m", "e")):
            span = region.project(unit(2, idx))
            lo, hi = span.lo.value, span.hi.value
            result[str(ratio)][name] = [str(lo), str(hi)]
            require(-200 < lo <= hi < 200, name)
            if ratio == Q(3, 4):
                v = run.report["projections"][name]
                require(Q(v["outer"][0][0]) <= lo <= Q(v["inner"][0][0]), name)
                require(Q(v["inner"][-1][1]) <= hi <= Q(v["outer"][-1][1]), name)
    require(result["1/2"] == result["0"], "solar redundancy")
    require(result["3/4"]["e"] == ["-5662160/42131", "231115/1546"], "conditional interval")
    require(result["1"]["e"] == ["-1207155/10822", "176115/1546"], "equal source")
    return {
        "earth_signal": [str(signal.lo.value), str(signal.hi.value)],
        "threshold": str(limit),
        "fixed_source": result,
    }


def study(directory, verify_lean):
    def case(name, data, proof=True):
        run = measure.experiment(data)
        r = run.report
        require(r["status"] == "ENCLOSED", name)
        write_file(directory / (name + ".json"), encode(r))
        if proof:
            source = run.certificate()
            if verify_lean:
                verify(source, theorem=THEOREM)
            write_file(directory / (name + ".lean"), source)
        print(name, r["status"], r["search"]["visited"], flush=True)
        return run

    d = measure.load(EXAMPLES / "dilaton.toml")
    a = case("dilaton", d)
    u = case("gradient", d | {"joint": d["joint"] | {"target": "u"}})
    require(a.report["cells"] == u.report["cells"], "different observations")
    require(a.report["recommendation"]["next"] == "electric", "coupling")
    require(u.report["recommendation"]["next"] == "clock", "gradient")
    require(a.report["relation"]["coefficients"] == {"a": "1", "u": "20"}, "link")
    for key, domain in d["joint"]["bounds"].items():
        require(a.report["projections"][key]["inner"] == [domain], key)
    checks = {"design": {k: cross_plan(run) for k, run in (("a", a), ("u", u))}}
    field = case("field", measure.with_readings(d, ["electric=12661/100000"]), False)
    pair = case(
        "updated", measure.with_readings(field.report["input"], ["clock=1358744/1000000"]), False
    )
    for run in (a, field, pair):
        inside(run.report, (Q(1), Q(7, 20)))

    discovery = measure.load(EXAMPLES / "discovery.toml")
    require("geometry" not in discovery["observed"], "holdout")
    tests = {}
    for linear in (False, True):
        obs = synthetic(discovery, linear)
        truth = obs.pop("geometry")
        name, key = ("linear", "b") if linear else ("discovery", "a")
        if not linear:
            require(
                {k: Q(v) for k, v in obs.items()}
                == {k: Q(v) for k, v in discovery["observed"].items()},
                "rounded data",
            )
            obs = discovery["observed"]
        r = case(name, discovery | {"observed": obs}).report
        inside(r, (Q(int(not linear)), Q(int(linear)), Q(7, 20)))
        require(r["minimum"] == {"count": 1, "supports": [[key]], "certified": True}, name)
        other = "a" if linear else "b"
        model = next(m for m in r["models"] if m["allowed"] == [key])
        require(
            next(m["status"] for m in r["models"] if m["allowed"] == [other]) == "REJECTED", name
        )
        bounds = model["predictions"]["geometry"]
        require(any(Q(lo) <= Q(truth) <= Q(hi) for lo, hi in bounds), name)
        tests[name] = {"allowed": [key], "metric_reading": truth, "predicted_reading": bounds}
    checks["holdout"] = tests

    fall = case("fall", measure.load(EXAMPLES / "fall.toml"))
    inside(fall.report, (Q(0), Q(0), Q(1)))
    checks["solar"] = freefall(fall)
    if verify_lean:
        verify(
            (EXAMPLES / "Solar.lean").read_text(),
            theorem="Solar.threshold",
            also=("Solar.range", "Solar.endpoints", "Solar.eliminate"),
        )
        print("LEAN_VERIFIED")
    write_file(directory / "controls.json", encode(checks))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    study(args.directory, args.verify)
