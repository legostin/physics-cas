"""Rebuild the Hessian from invariant variables and check the metric slope independently."""

import argparse
import json
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import causality, causality_lean, lab, workflow
from physics_cas.causality_cone import reduce_axes
from physics_cas.causality_mix import synthesize
from physics_cas.causality_symbol import check, pairing, strings
from physics_cas.expressions import Expressions, symbols
from physics_cas.extend_tensor import hessian
from physics_cas.geometry import Metric
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("gauss", "hidden", "coupled", "hayward", "rn", "mixed", "aligned", "recover")


def read(key):
    return tomllib.loads((ROOT / f"examples/causality/{key}.toml").read_text())


def metric():
    v, r, z, p = sp.symbols("v r z p")
    f = sp.Function("f")(r)
    g = sp.diag(-f, 0, r * r / (1 - z * z), r * r * (1 - z * z))
    g[0, 1] = g[1, 0] = 1
    metric = Metric((v, r, z, p), g)
    mixed = (2 * metric.inverse * metric.ricci).applyfunc(sp.cancel)
    # Trace terms cancel in the angular-radial difference.
    check(mixed == sp.diag(mixed[0, 0], mixed[0, 0], mixed[2, 2], mixed[2, 2]))
    flux = sp.cancel(r**4 * (mixed[2, 2] - mixed[0, 0]))
    check(sp.expand(flux - r**4 * f.diff(r, 2) + 2 * r * r * (f - 1)) == 0)
    radial = sp.cancel(mixed[0, 0] - sp.trace(mixed) / 2)
    check(sp.cancel(radial - 2 * (r * f.diff(r) + f - 1) / r**2) == 0)
    check(sp.cancel(r**5 * radial.diff(r) / 2 - flux) == 0)
    M, w = sp.symbols("M w")
    law = 1 - 2 * M * r**2 / (r**3 + w)
    expr = sp.factor(flux.subs(f, law).doit())
    slope = sp.factor(expr.diff(r) * r / 2)
    check(sp.cancel(slope - 18 * M * w * r**7 * (7 * w - 2 * r**3) / (r**3 + w) ** 4) == 0)
    check(sp.cancel(-sp.trace(mixed).diff(r) - 2 * flux.diff(r) / r**4) == 0)
    floor = sp.factor(1 - slope / expr)
    check(sp.cancel(floor - 1 - (r**3 - 7 * w / 2) / (r**3 + w)) == 0)
    return {
        "flux": str(flux),
        "hayward": str(expr),
        "slope": str(slope),
        "hayward_floor": str(floor),
    }


def reconstruct(split, t):
    """Use the local invariant chain rule of study 051 for each field, then the mixed Hessian."""
    m = split.m
    X, B, L = split.action()
    scale = 1 / sp.sqrt(t)
    at = {b: scale for b in B} | {
        x: c * scale - 1 / scale for x, c in zip(X, split.profiles, strict=True)
    }
    jac = sp.diag(*([split.d] * m + [1] * m))
    longitudinal = jac * sp.hessian(L, tuple(X) + tuple(B)).subs(at) * jac
    out = sp.zeros(10 * m)
    entries = hessian()["entries"]
    names = symbols(["e", "b", "D", "H", "w", "v", "j"])
    parser = Expressions(names)
    for i in range(m):
        vals = [
            at[X[i]] / (split.d * scale),
            1,
            split.d * L.diff(X[i]).subs(at) / scale,
            -L.diff(B[i]).subs(at) / scale,
            0,
            0,
            0,
        ]
        lookup = dict(zip(names, vals, strict=True))
        indices = list(range(i * 4, i * 4 + 4)) + list(range(4 * m + i * 6, 4 * m + i * 6 + 6))
        signs = [1, -1, -1, -1, 1, 1, 1, 1, 1, 1]
        for key, expr in entries.items():
            a, b = map(int, key.split(","))
            val = parser.parse(expr).subs(lookup) * signs[a] * signs[b]
            j, k = indices[a], indices[b]
            out[j, k] = out[k, j] = sp.cancel(val)
    idx = [4 * i for i in range(m)] + [4 * m + 6 * i + 3 for i in range(m)]
    for i, a in enumerate(idx):
        for j, b in enumerate(idx):
            out[a, b] = sp.cancel(longitudinal[i, j])
    return out


def check_split(parent, data):
    split, t = synthesize(parent, data["input"]["mix"])
    sys = split.response(t)
    m = split.m
    check(sys.hessian == reconstruct(split, t))
    check(
        sys.positive and reduce_axes(sys) == {"boosts": [1], "rotations": [[2, 3]], "axes": [2, 4]}
    )
    q = sp.Matrix([(c + t) / split.d for c in split.profiles])
    a = sp.zeros(4 * m, 1)
    for i in range(m):
        a[i * 4] = q[i]
    w = pairing(a, sys.K)
    trial = -pairing(a, sys.temporal([0, 0, 0, 1], 0)) / w
    check(trial >= sp.Rational(data["mix"]["fastest_squared_at_least"]) > 8)
    check(data["ward"]["q"] == strings(q))
    counts = {}
    for name in ("angular", "fibre"):
        modes = data["modes"][name]
        check(modes["nonreal"] == 0 and modes["polarizations"] == 3 * m)
        real = modes["real"]
        counts[name] = sum(j for lo, _, j in real if sp.Rational(lo) > 1)
        check(counts[name] > 0)
    check(sp.Rational(real[-1][1]) ** 2 >= trial)
    return {
        "fields": m,
        "fibre_trial_squared": str(trial),
        "above_one": counts,
        "independent_hessian_entries": sys.hessian.rows * (sys.hessian.rows + 1) // 2,
    }


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/causality.toml")
    results = flow["results"]
    parent = results["parent"]
    check(parent == json.loads((ROOT / "reports/extend/outside.json").read_text()))
    reports = {k: results[k] for k in ("mixed", "more", "hidden", "hayward")}
    reports.update(
        {
            k: causality.study(read(k))
            for k in ("gauss", "coupled", "plane", "rn", "aligned", "recover")
        }
    )
    for key, m in (("three", 3), ("four", 4)):
        spec = read("mixed")
        spec["mix"]["fields"] = m
        reports[key] = causality.from_extend(parent, spec)
    checks = [check_split(parent["circle"], reports[k]) for k in ("mixed", "three", "four")]
    check(reports["coupled"]["cone"]["status"] == reports["plane"]["cone"]["status"] == "inside")
    extra = {"metric": metric(), "mixed": checks}
    for key, data in reports.items():
        lab.write_file(folder / (key + ".json"), lab.encode(data))
    lab.write_file(folder / "identities.json", lab.encode(extra))
    lab.write_file(folder / "causality.json", lab.encode(flow))
    for key in LEAN:
        src = causality_lean.certificate(reports[key])
        lab.write_file(folder / (key + ".lean"), src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=causality_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
