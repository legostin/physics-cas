"""Exact identities, separate inputs and numerical controls for study 048."""

import argparse
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import duality, duality_lean, lab, workflow
from physics_cas.duality_family import (
    A,
    L,
    N,
    b,
    c,
    factor,
    g,
    geometry,
    h,
    lam,
    n,
    q,
    r,
    recover,
    s,
    speed,
    t,
    transport,
    x,
)
from physics_cas.duality_maps import check, show
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("blind", "negative", "nonlinear", "modes")


def read(name):
    return tomllib.loads((ROOT / f"examples/duality/{name}.toml").read_text())


def identities():
    p = speed(q, lam)
    potential = p * factor(q, L, A, c)
    reduced = sp.Poly(sp.cancel((p * potential.diff(x)) ** 2 - 36 / c * potential**3), x)
    check(reduced.degree() == 17 and sp.factor(reduced.LC() - 48 * c * q**5 * (A - c)) == 0)
    geo = geometry()
    check(sp.cancel(geo[q] - geo[r].subs(t, 1 / t)) == 0)
    check(sp.cancel(geo[s] * geo[s].subs(t, 1 / t) - 1) == 0)
    check(sp.cancel(geo[q].diff(t) - 9 / (2 * (2 * t + 1) ** 3)) == 0)
    charge_gap = sp.factor(geo[q] - geo[r])
    check(
        sp.cancel(charge_gap * 2 * (t + 2) ** 2 * (2 * t + 1) ** 2 - 9 * (t**3 - 1) * (t + 1)) == 0
    )
    angular = recover()[1]
    check(sp.expand(angular - (L * (L - 2) * t**2 - 2 * L * N * t + N * (N - 2))) == 0)
    check(sp.cancel(angular - t**2 * angular.subs({t: 1 / t, L: N, N: L}, simultaneous=True)) == 0)
    check(sp.expand(sp.discriminant(angular, t) - 8 * L * N * (L + N - 2)) == 0)
    # An alternative template supports the full equal-background ladder with
    # gap two. Test *both* eigenvalue equations at symbolic n, then break it.
    law = {b: 2, c: 10, h: 12, g: 16}
    l1, l2 = (n + 2) * (n + 3), n * (n + 1)
    e2 = sp.expand(l2 - l1 + law[c])
    e1 = sp.expand(2 * law[c] - e2)
    for level, root in ((l1, e1), (l2, e2)):
        check(sp.expand(root * (root - law[h]) - law[g] * (level - law[b])) == 0)
    obstruction = sp.factor(transport()[2].subs(law))
    check(sp.cancel(obstruction + 36 * (t**2 - 1) / (2 * t + 1) ** 2) == 0)
    return {
        "degree": reduced.degree(),
        "leading": show(reduced.LC()),
        "charge_gap": show(charge_gap),
        "discriminant": show(sp.discriminant(angular, t)),
        "ladder_only": {
            "law": {str(k): v for k, v in law.items()},
            "d": 2,
            "source": show(e1),
            "target": show(e2),
            "obstruction": show(obstruction),
        },
    }


def generate(folder, lean):
    reports = {name: duality.study(read(name)) for name in LEAN}
    result = reports["modes"]
    check(result["count"] == 9 and result["rational"] == 7)
    pair = result["pairs"]["2_3"][1]
    check(
        pair["blind"] == {k: v for k, v in reports["blind"].items() if k not in ("input", "format")}
    )
    check(reports["negative"]["gcd"] == "1")
    reports["scattering"] = duality.observe(result, read("probe"))
    middle = reports["scattering"]["probe"]["scattering"][1]
    check(0.57060 < float(middle["source_probability"]) < 0.57061)
    check(float(middle["unscaled_probability"]) < 1e-11)
    for k, v in reports.items():
        lab.write_file(folder / (k + ".json"), lab.encode(v))
        if k in LEAN:
            lab.write_file(folder / (k + ".lean"), duality_lean.certificate(v))
    lab.write_file(folder / "identities.json", lab.encode(identities()))
    run = workflow.run(ROOT / "examples/workflow/duality.toml")
    for step, name in [("predictions", "modes"), ("scattering", "scattering")]:
        combined = run["results"][step]
        check(combined["geometry"]["components"] == 21)
        check(
            {k: v for k, v in combined.items() if k not in ("geometry", "input")}
            == {k: v for k, v in reports[name].items() if k != "input"}
        )
    lab.write_file(folder / "duality.json", lab.encode(run))
    if lean:
        for name in LEAN:
            source = (folder / (name + ".lean")).read_text()
            print(name, verify(source, theorem=THEOREM, also=duality_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
