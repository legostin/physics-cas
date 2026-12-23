"""Compare the solver with unrestricted local two-forms and direct curvature calculations."""

import argparse
import json
import tomllib
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path

import sympy as sp

from physics_cas import lab, uplift, uplift_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.uplift_system import check

from .uplift_jets import check_dimension

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("minimal", "pair", "pure", "ghost", "without", "contrast", "thermal", "boundary")


def read(name):
    return tomllib.loads((ROOT / f"examples/uplift/{name}.toml").read_text())


def mat(rows):
    return sp.Matrix([[sp.Rational(s) for s in row] for row in rows])


def tensor(report):
    data = report["reduction"]
    action = data["action"]
    L = mat(data["forms"])
    G = mat(action["kinetic"])
    t = mat([report["input"].get("twist", ["1"] + ["0"] * (L.cols - 1))]).T
    C = {}
    for label, value in action["chern"].items():
        ix = [int(k) - 1 for k in label.split("_")[1:]]
        for idx in permutations(ix):
            C[idx] = sp.Rational(value)
    # Compare both pulled-back tensors entry by entry with the dimension-free formula.
    J = sp.diag(*([sp.Matrix([[0, -1], [1, 0]])] * (L.cols // 2)))
    u = J * t
    eye = sp.eye(L.cols)
    check(L.T * G * L == 2 * eye - 2 * t * t.T + u * u.T)
    count = 0
    for a, b, c in combinations_with_replacement(range(L.cols), 3):
        actual = sum(val * L[i, a] * L[j, b] * L[k, c] for (i, j, k), val in C.items())
        expected = sum(
            u[i] * (t[j] * t[k] - eye[j, k]) for i, j, k in ((a, b, c), (b, c, a), (c, a, b))
        )
        check(actual == expected)
        count += 1
    return L, G, t, C, count


def general_fields(report):
    """No symmetry assumptions on field components. Use the Lorentz Hodge star directly."""
    L, G, t, C, count = tensor(report)
    eta = sp.diag(-1, 1, 1, 1)
    slots = list(combinations(range(4), 2))

    def star(a):
        raised = eta * a * eta
        return sp.Matrix(
            4, 4, lambda i, j: sum(sp.LeviCivita(i, j, k, l) * raised[k, l] for k, l in slots)
        )

    def wedge(a, b):
        return sum(
            sp.LeviCivita(i, j, k, l) * a[i, j] * b[k, l] for i, j in slots for k, l in slots
        )

    def add(items):
        return sum(items, sp.zeros(4))

    def norm(a):
        return sp.trace(eta * a)

    U = []
    for i in range(L.cols // 2):
        f = sp.zeros(4)
        for j, k in slots:
            f[j, k] = sp.Symbol(f"f{i}_{j}{k}")
        f -= f.T
        U.extend((f, star(f)))

    def form(row):
        return add(v * a for v, a in zip(row, U, strict=True))

    K = form(t)
    A = [form(row) for row in L.tolist()]
    stress = add(G[i, j] * a * eta * b.T for i, a in enumerate(A) for j, b in enumerate(A))
    circle = K * eta * K.T
    lower = add(f * eta * f.T for f in U[::2])
    horizontal = (
        2 * lower - eta * norm(lower) / 2 - circle / 2 - stress / 2 + eta * norm(stress) / 12
    )
    check(all(sp.expand(v) == 0 for v in horizontal))
    check(sp.expand(norm(circle) / 4 + norm(stress) / 12) == 0)
    for i in range(len(A)):
        derivative = sum(G[i, j] * wedge(star(a), K) for j, a in enumerate(A) if G[i, j])
        sources = sum(c * wedge(A[j], A[k]) for (a, j, k), c in C.items() if a == i)
        check(sp.expand(derivative + sources) == 0)
    return {
        "components": len(U) * 3,
        "cubic_entries": count,
        "horizontal": 10,
        "vertical": 1,
        "gauge": len(A),
    }


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/uplift.toml")
    results = flow["results"]
    reports = {k: results[k] for k in ("contrast", "thermal", "electric", "dyons")}
    for name in ("cross", "ladder"):
        check(results[name] == json.loads((ROOT / f"reports/channels/{name}.json").read_text()))
    for name in (
        "minimal",
        "pair",
        "triple",
        "four",
        "rotated",
        "pure",
        "ghost",
        "without",
        "boundary",
    ):
        reports[name] = uplift.study(read(name))
    for name, rank, size in zip(
        ("minimal", "pair", "triple", "four"), (2, 16, 50, 112), (1, 4, 8, 13), strict=True
    ):
        plan = reports[name]["reduction"]["design"]
        check(plan["minimal"] and plan["rank"] == rank and len(plan["added"]) == size)
    check(reports["dyons"]["chart"]["competitor"] == {"H3_vrzp": "2*E2*P2/r**2"})
    check(reports["thermal"]["patches"]["l1"]["status"] == "no_torus")
    check(
        all(
            reports[name]["reduction"]["status"] == "excluded"
            for name in ("pure", "ghost", "without")
        )
    )
    extra = {
        "jets": [check_dimension(i) for i in (1, 2, 3)],
        "local_forms": {
            k: general_fields(reports[k]) for k in ("minimal", "pair", "triple", "four", "rotated")
        },
    }
    lab.write_file(folder / "identities.json", lab.encode(extra))
    lab.write_file(folder / "uplift.json", lab.encode(flow))
    for key, data in reports.items():
        lab.write_file(folder / (key + ".json"), lab.encode(data))
    for key in LEAN:
        src = uplift_lean.certificate(reports[key])
        lab.write_file(folder / (key + ".lean"), src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=uplift_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
