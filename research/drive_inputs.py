"""Study 038. Recover competitors without giving the action to the inverse solver."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas.drive_models import Action, check
from physics_cas.drive_search import design_input, serialize, study
from physics_cas.feedback_search import audit as feedback_audit
from physics_cas.passive_lift import companion, extend
from physics_cas.passive_models import Candidate
from physics_cas.passive_search import audit as passive_audit

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/drive"
CHANNELS = ["E", "G"]
FILTERS = {"E": ["1", "1/2"], "G": ["0", "1", "-1/3"]}


def old_actions():
    old = passive_audit(json.loads((ROOT / "reports/passive/opened.json").read_text()))

    def convert(m, mass):
        n = mass.rows
        s = mass * sp.Matrix(m["transition"])[:n, :n]
        sensors = sp.Matrix([m["sensors"][c][1][:n] for c in CHANNELS])
        return Action(m.get("name", m.get("target")), mass, s, sensors, Q(9, 16))

    return (
        convert(old["input"]["models"][0], sp.eye(2)),
        convert(old["lift"], sp.eye(3)),
        convert(old["input"]["models"][2], 10 * sp.eye(2)),
    )


def axial_actions():
    prior = feedback_audit(json.loads((ROOT / "reports/feedback/exact.json").read_text()))
    raw = prior["entries"]
    mat = sp.Matrix([[raw[f"A[{c},{d}]"]["range"][0] for d in CHANNELS] for c in CHANNELS])
    check(mat == sp.Matrix([[225, 36], [36, 129]]) / 16)
    k = 2 * sp.eye(2) - mat / 16
    matrix = companion(k.tolist(), Q(1))
    candidate = Candidate(
        "axial", matrix, {"E": (0, (1, 0, 0, 0)), "G": (0, (0, 1, 0, 0))}, Q(1), Q(0), Q(0)
    )
    extra, _ = extend(candidate, "indirect")
    return (
        Action("axial", sp.eye(2), k, sp.eye(2), Q(1)),
        Action("indirect", sp.eye(3), sp.Matrix(extra.transition)[:3, :3], sp.eye(3)[:2, :], Q(1)),
    )


def excite(m, spec, pulse):
    # Independent forward recurrence. The search engine uses convolution and LP.
    n = spec["samples"]
    data = {}
    for label, _, v, _ in spec["runs"]:
        x = prev = sp.zeros(m.mass.rows, 1)
        ys = []
        values = []
        for i, f in enumerate(pulse[:n]):
            x, prev = (
                m.mass.inv() * (m.stiffness * x + m.ports.T * sp.Matrix(v) * f) - m.lag * prev,
                x,
            )
            ys.append(m.ports * x)
            reading = []
            for j, c in enumerate(spec["channels"]):
                taps = spec.get("filters", {}).get(c, ["1"])
                reading.append(
                    str(sum(sp.Rational(g) * ys[i - t][j] for t, g in enumerate(taps[: i + 1])))
                )
            values.append(reading)
        data[label] = values
    for label, _, i, _ in spec.get("monitors", []):
        data[label] = str(pulse[i])
    return data


def source(m):
    # A nonnegative four-tick pulse P_a(z)(1+z/2).
    a = Q(m.stiffness[0, 0])
    return [Q(1), Q(1, 2) - a, m.lag - a / 2, m.lag / 2] + [Q(0)] * 10


def training(m, pulse, error="0"):
    base = {
        "channels": CHANNELS,
        "samples": 10,
        "error": error,
        "filters": FILTERS,
        "runs": [["pushE", "shared", ["1", "0"], 1], ["pushG", "shared", ["0", "1"], 1]],
    }
    return base | {"data": excite(m, base, pulse)}


def options(*known):
    runs = [["pushE", "pulse", ["1", "0"], 1], ["pushG", "pulse", ["0", "1"], 1]]
    for name, x, y in [("north", 3, 4), ("south", 3, -4), ("rise", 4, 3), ("fall", 4, -3)]:
        runs.append([name, "pulse", [str(Q(x, 5)), str(Q(y, 5))], 1])
    return {
        "channels": CHANNELS,
        "samples": 6,
        "error": "1/2000",
        "filters": FILTERS,
        "runs": runs,
        "budget": 2,
        "models": [m.input() for m in known],
        "monitors": [[f"ref{i}", "pulse", i, 1] for i in (0, 1, 2)],
    }


def cases():
    direct, relay, mixed = old_actions()
    pulse = source(relay)
    blind = training(relay, pulse)
    # Add deterministic errors within 1/2000 to the filtered series.
    noisy = training(relay, pulse, "1/2000")
    for data in noisy["data"].values():
        for t, row in enumerate(data):
            for j, val in enumerate(row):
                row[j] = str(Q(val) + Q(((3 * t + 2 * j) % 5) - 2, 5000))
    template = options(direct, mixed)
    planned = design_input(study(blind), template)
    noisy.update(models=planned["models"][2:], budget=0)
    result = study(planned)
    selected = result["plan"]["selected"]
    check(selected == ["fall", "ref1"])
    heldout = [Q(6, 5), Q(1, 7), Q(-1, 3), Q(2, 5), Q(1, 9), Q(-2, 11)]
    observations = {k: v for k, v in excite(relay, planned, heldout).items() if k in selected}
    rn, extended = axial_actions()
    control = training(extended, [Q(1), Q(1, 5), Q(-1, 7)] + [Q(0)] * 7)
    return (
        {
            "training": blind,
            "noisy": noisy,
            "two": training(direct, pulse),
            "plan": planned,
            "opened": planned | {"data": observations},
            "axial": control,
            "ordinary": training(rn, [Q(1)] + [Q(0)] * 9),
        },
        template,
        observations,
    )


def rebuild(write=False):
    specs, template, opened = cases()
    for name, spec in (specs | {"options": template, "readings": {"data": opened}}).items():
        src = serialize(spec)
        path = EXAMPLES / (name + ".toml")
        if write:
            path.write_text(src)
        check(path.read_text() == src)
    return specs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    rebuild(parser.parse_args().write)
