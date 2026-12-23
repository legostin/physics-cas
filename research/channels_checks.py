"""Reconstruct the old local example and test phase-free power predictions."""

import argparse
import json
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import channels, channels_lean, lab, workflow
from physics_cas.channels_inverse import check, solve
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("ambiguous", "polynomial", "ladder", "cross")


def read(name):
    return tomllib.loads((ROOT / f"examples/channels/{name}.toml").read_text())


def archive(name):
    return json.loads((ROOT / "reports" / name).read_text())


def local(spectrum):
    _, (model,), coords = solve(spectrum)
    x, e, w, k = coords
    p = x**2 - 2 * x**3 + e**2 * x**4 - k
    # Start from the gauge invariant KI equations, before diagonalization.
    metric = 1 - 2 * x + e**2 * x**2 - k / x**2
    h = w**2 + 2 * metric + x * metric.diff(x)
    H = sp.Matrix([[w**2 + 2 + 4 * e**2 * x**2, e * x * w**2], [4 * e * x, h]])
    change = sp.diag(1, w / 2)
    coupled = sp.Matrix(
        [
            [model.mean + model.diagonal, model.coupling],
            [model.coupling, model.mean - model.diagonal],
        ]
    )
    check(all(sp.cancel(v) == 0 for v in coupled - p * change * H * change.inv()))
    sample = {x: sp.Rational(4, 9), e: sp.Rational(9, 16), w: 2, k: 0}
    recovered = (coupled / (x * p)).subs(sample)
    prior = archive("feedback/exact.json")["entries"]
    for i, row in enumerate("EG"):
        for j, col in enumerate("EG"):
            label = f"A[{row},{col}]"
            check(prior[label]["range"] == [str(recovered[i, j])] * 2)
    return [[str(v) for v in row] for row in recovered.tolist()]


def verify_ladder(report):
    power = report["power"]
    n = len(power["patches"])
    expected = {f"l{k}": 2 * k + 1 for k in range(1, n + 1)}
    check(power["balance"] == {"multiplicities": expected, "id": n - 1, "factor": "3"})
    for ell in range(2, n + 1):
        z = power["targets"][f"l{ell}.b"]
        check(Q(z["gain"]) == Q(5 * ell - 2, 2 * (ell + 2)))
        weights = {f"l{ell}.a": Q(ell - 1, ell + 2)}
        for j in range(1, ell):
            weights[f"l{j}.a"] = Q(
                (-1) ** (ell - 1 - j) * 3 * j * (j + 1) * (2 * j + 1),
                (ell - 1) * ell * (ell + 1) * (ell + 2),
            )
        check({k: Q(v) for k, v in z["coefficients"].items()} == weights)
    test = report["observation"][0]
    given = test["given"]
    observed = test["test"]
    # Independently add the two towers with 2l+1 weights including the dipole.
    total_a = sum(Q(v) * Q(given[k + ".a"]) for k, v in expected.items())
    total_b = sum(Q(v) * Q(observed.get(k + ".b", "0")) for k, v in expected.items())
    tip = Q(given["l1.a"])
    for ell in range(2, n + 1):
        tip = ((2 * ell + 1) * Q(given[f"l{ell}.a"]) - (ell - 1) * tip) / (ell + 2)
    check(abs(total_a - total_b - 3 * tip) < Q(1, 10**19) and tip > 0)
    check(Q(test["control"]["max_error"]) > Q(1, 500))
    return {"weighted_a": str(total_a), "weighted_b": str(total_b), "tip": str(tip)}


def bridge(report):
    r = report["observation"][0]
    z = {k: Q(v) for k, v in (r["given"] | r["test"]).items()}
    first = (15 * z["left.b"] - 4 * z["left.a"]) / 11
    second = (10 * z["right.a"] - 3 * z["right.b"]) / 7
    probe = archive("duality/scattering.json")["probe"]["scattering"][1]
    check(Q(r["frequency"]) == Q(probe["source"]))
    check(
        abs(first - second) < Q(1, 10**20)
        and abs(first - Q(probe["source_probability"])) < Q(1, 10**15)
    )
    check(Q(r["control"]["max_error"]) > 1)
    return {"first": str(first), "second": str(second), "prior": probe["source_probability"]}


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/channels.toml")
    results = flow["results"]
    reports = {k: results[k] for k in ("ambiguous", "calibrated", "cross", "ladder")}
    reports.update({k: channels.study(read(k)) for k in ("axial", "excluded", "polynomial")})
    for key in ("cross", "ladder"):
        check(reports[key]["spectrum"] == reports["axial"]["input"]["spectrum"])
        check(reports[key]["inverse"] == reports["axial"]["inverse"])
    reports.update(cross_check=results["pairCheck"], ladder_check=results["ladderCheck"])
    extra = {
        "local": local(reports["cross"]["spectrum"]),
        "ladder": verify_ladder(reports["ladder_check"]),
        "cross": bridge(reports["cross_check"]),
    }
    lab.write_file(folder / "identities.json", lab.encode(extra))
    lab.write_file(folder / "channels.json", lab.encode(flow))
    for key, data in reports.items():
        lab.write_file(folder / (key + ".json"), lab.encode(data))
    for key in LEAN:
        src = channels_lean.certificate(reports[key])
        lab.write_file(folder / (key + ".lean"), src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=channels_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
