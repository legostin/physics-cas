"""Independent action, cone and measurement checks for study 055."""

import argparse
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import causality, hidden, hidden_lean, lab, workflow
from physics_cas.causality_symbol import check, strings
from physics_cas.hidden_cone import parameter, pencil, scale
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("three", "volume", "repair", "conflict")


def read(key):
    return tomllib.loads((ROOT / f"examples/hidden/{key}.toml").read_text())


def matrix(values):
    a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r = values
    return sp.Matrix(
        [
            [a + sp.I * l, d + sp.I * o, g + sp.I * r],
            [b - sp.I * k, e - sp.I * n, h - sp.I * q],
            [c + sp.I * j, f + sp.I * m, i + sp.I * p],
        ]
    )


def density(F, k):
    G = F.T * F
    return sp.re(G.trace()) / 2 + F.det() * F.det().conjugate() * (
        1 + k * (G * G.conjugate()).trace()
    )


def controls(runs):
    """Probe the original component action without the invariant chain rule."""
    result = {}
    s, k = scale, parameter
    L = sp.Symbol("l", real=True)
    h = sp.Symbol("h", real=True)
    F = sp.Matrix([[1, 0, 1], [-sp.I, 0, sp.I], [0, 2, 0]]) * s / 2
    test = sp.Matrix([[0, 1, 0], [0, sp.I, 0], [0, 0, L]])
    q = sp.expand(density(F + h * test, k)).coeff(h, 2) * 2
    expected = L**2 - 2 * (1 + 3 * k * s**4 / 2) * s**4 * L + k * s**8 * (1 + L**2)
    check(sp.expand(q - expected) == 0)
    request = runs["repair"]["input"]
    _, space, _, sample = hidden.run(request)
    M = pencil(space, (1, k), request["rays"]["cross"])
    v = sp.Matrix([0, 0, 0, 1, 0, 0, 0, 0, L])
    check(sp.expand(v.dot(M * v) - q) == 0)
    witness = sp.factor(q.subs(L, s**4))
    check(sp.expand(witness - s**8 * (k - 1 - 3 * k * s**4 + k * s**8)) == 0)
    result["trial"] = str(q)
    result["obstruction"] = str(witness)
    # Evaluate at a non-symmetric point. The Hessian includes every electric
    # and magnetic component, including the constrained longitudinal modes.
    values = sp.symbols("u0:18", real=True)
    point = [sp.Rational(j - 7, 120) for j in range(18)]
    direct = sp.hessian(density(matrix(values), 2), values).xreplace(
        dict(zip(values, point, strict=True))
    )
    direct = direct.applyfunc(sp.expand)
    compiled = hidden.hidden_cone.hessian(space, sample, point)
    check(direct == compiled, str(list((direct - compiled).todok().items())[:2]))
    result["mixed"] = {
        "point": strings(point),
        "trace": str(direct.trace()),
        "det": str(direct.det()),
    }
    # Derive synthetic observations directly from the original action.
    for item in runs["tenth"]["input"]["readings"]:
        coords = [sp.Rational(item["point"].get(key, "0")) for key in space.order]
        C = sp.diag(s, s * h, s * h) * matrix(coords)
        actual = sp.expand(density(C, 2)).coeff(s, item["degree"]).coeff(h, item["order"])
        check(actual == sp.Rational(item["value"]))
    # Check both symbols on the same finite crossed background.
    for name in ("broken", "fixed"):
        sys, _ = causality.build(runs[name]["input"])
        check(sys.positive)
        check(sys.spectrum([0, 0, 1], fast=True) == runs[name]["modes"]["beam"])
    return result


def inventory():
    counts = []
    for m, d in ((1, 4), (2, 4), (2, 6), (2, 8), (3, 4), (3, 6), (3, 8)):
        r = hidden.study({"fields": m, "degree": d})
        data = r["space"]
        plan = r["fit"]["plan"]
        rank = sp.Matrix([list(map(sp.Rational, p["weights"])) for p in plan]).rank()
        check(rank == data["hidden"] == len(plan))
        counts.append(
            {
                "fields": m,
                "degree": d,
                "terms": data["terms"],
                "visible": data["visible_rank"],
                "hidden": rank,
                "orders": sorted({p["order"] for p in plan}),
            }
        )
    return counts


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/hidden.toml")
    runs = flow["results"]
    check(runs["fixed"]["interaction"] == runs["tenth"]["example"])
    check(runs["repair"]["input"]["readings"] == runs["volume"]["input"]["readings"])
    lab.write_file(folder / "hidden.json", lab.encode(flow))
    for k, item in runs.items():
        lab.write_file(folder / (k + ".json"), lab.encode(item))
    lab.write_file(folder / "identities.json", lab.encode(controls(runs)))
    lab.write_file(folder / "inventory.json", lab.encode(inventory()))
    for k in LEAN:
        src = hidden_lean.certificate(runs[k])
        lab.write_file(folder / (k + ".lean"), src)
        if lean:
            print(k, verify(src, theorem=THEOREM, also=hidden_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
