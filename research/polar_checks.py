"""Analytic and independent local-action checks for the paired probe experiment."""

import argparse
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import causality, lab, polar, polar_lean, workflow
from physics_cas.causality_symbol import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("electric", "low", "impossible", "direct")
RUNS = ("born", "electric", "plus", "minus", "low", "high", "impossible", "four", "restricted")


def read(key):
    return tomllib.loads((ROOT / f"examples/polar/{key}.toml").read_text())


def classify():
    """Solve for the invisible determinant coupling on the electric axis."""
    s, u, v, z = sp.symbols("s u v z", real=True)
    a, delta = (1 / s + s) / 2, (1 / s - s) / 2
    w, theta = a - delta * u, delta * v
    B = sp.Matrix([[1, -theta], [-theta, w**2 + theta**2]]) / w
    target = (z - 1) * (z - s**2)
    diff = sp.factor((z * B - s * sp.eye(2)).det() - target)
    locus = sp.factor(sp.cancel(-w * diff / (s * z * delta**2)))
    check(locus == u**2 + v**2 - 1)
    # Check the aligned square root and the orthogonal rank-one factors
    # away from that axis, with all four field components independent.
    e = sp.Matrix(sp.symbols("e1 e2", real=True))
    b = sp.Matrix(sp.symbols("b1 b2", real=True))
    q = e + sp.I * b
    Z = q * q.T / 2
    P = Z.conjugate() * Z
    Q = Z.adjugate() * Z.adjugate().conjugate()
    gamma = u + sp.I * v
    K = Z.conjugate() - gamma * Z.adjugate()
    H = K * K.conjugate()
    identity = sp.eye(2)
    size = (e.dot(e) + b.dot(b)) / 2
    real = sp.re(Z.trace())
    R = 1 - 2 * real + real**2 - P.trace()
    for M in (
        H - P - (u**2 + v**2) * Q,
        P + Q - size**2 * identity,
        Z.adjugate() * q,
        (K + (1 - real) * identity) * q - (1 + b.dot(b)) * e - sp.I * (1 - e.dot(e)) * b,
    ):
        check(M.applyfunc(sp.expand).is_zero_matrix)
    check(sp.expand(R - (1 - e.dot(e)) * (1 + b.dot(b))) == 0)
    check(sp.expand((1 - real) ** 2 - size**2 - R) == 0)
    return {"spectral_residual": str(diff), "locus": str(locus), "target": str(target)}


def independent(prior, actions):
    """Recompute responses from local densities, not from the angular roots."""
    post = {k: polar.simulate(prior, item) for k, item in actions.items()}
    check(all(item["status"] == "identified" for item in post.values()))
    check(post["plus"]["posterior"]["center"] != post["minus"]["posterior"]["center"])
    for mode in ("angle", "tilt"):
        check(len({item["modes"][mode]["determinant"] for item in actions.values()}) == 1)
    for key, item in post.items():
        check(item["example"]["squared"] == "(z - 1)*(25*z - 16)**3/15625")
        check(actions[key]["cone"]["status"] == "inside")
    return post


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/polar.toml")
    runs = flow["results"]
    post = independent(runs["electric"], {k: runs[k] for k in ("plus", "minus")})
    check(post["plus"] == runs["low"] and post["minus"] == runs["high"])
    check(runs["low"] == polar.observe(runs["electric"], read("answer")))
    for i, result in enumerate((runs["low"], runs["high"])):
        check(runs["electric"]["extremes"][i]["matrix"] == result["example"]["matrix"])
    mixed = polar.from_atlas(runs["born"], {"point": "mixed"})
    actions = {
        key: causality.study(read(key) | {"point": {"a1": "2/5", "b1": "1/5", "a23": "1/2"}})
        for key in ("plus", "minus")
    }
    result = independent(mixed, actions)
    details = classify()
    for key in actions:
        details[key] = result[key]["input"]["readings"][0]
    other = {"mixed": mixed, "direct": polar.study(read("direct")), "identities": details}
    reports = {name: runs[name] for name in RUNS} | other
    lab.write_file(folder / "polar.json", lab.encode(flow))
    for key, data in reports.items():
        lab.write_file(folder / (key + ".json"), lab.encode(data))
    for key in LEAN:
        src = polar_lean.certificate(reports[key])
        lab.write_file(folder / (key + ".lean"), src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=polar_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
