"""Certificates for the compiled calibration and rational speed tests."""

import sympy as sp

from .atlas_completion import bound, omega
from .atlas_fit import fit, variables
from .causality_lean import form, gram
from .causality_symbol import check
from .synthesis_lean import Proof, _dual, _real
from .uplift_lean import equations, uniqueness
from .uplift_system import matrix

LEMMAS = tuple(
    "Atlas." + name
    for name in (
        "integrate",
        "mass",
        "obstruction",
        "short",
        "subtract",
        "sector",
        "wedge",
        "bothSigns",
    )
)


def product(row, col):
    return (
        " + ".join(f"{_real(a)} * {_real(b)}" for a, b in zip(row, col, strict=True) if a and b)
        or "(0 : ℝ)"
    )


def calibration(proof, report):
    spec = report["input"]
    run, _ = fit(variables(spec["fields"]), spec)
    if run.particular is None:
        rows = {v.kind: v for v in run.equations}
        conflict = report["law"]["conflict"]
        header, intro = equations([rows[k] for k in conflict])
        proof.claim(
            header + "(0 : ℝ) = 1",
            intro + "\n  " + _dual(list(map(sp.Rational, conflict.values()))),
        )
        return
    check(
        len(run.features) <= 20 and len(run.equations) <= 90, "Слишком большая матрица для экспорта"
    )
    for i, vec in enumerate((run.particular, *run.kernel)):
        goals = []
        for row in run.equations:
            value = row.rhs if i == 0 else 0
            goals.append(f"({product(row.row, vec)}) = {_real(value)}")
        proof.claim(" ∧\n    ".join(goals), "norm_num")
    if not run.kernel:
        pivots = matrix(run.equations)[:, :-1].T.rref()[1]
        uniqueness(proof, [run.equations[i] for i in pivots], run.particular)


def read(table):
    return sp.Matrix([[sp.Rational(v) for v in row] for row in table])


def check_point(proof, item):
    if item["status"] == "energy_excluded":
        return
    x = sp.Matrix(list(map(sp.Rational, item["state"])))
    p = sp.Matrix(list(map(sp.Rational, item["gradient"])))
    G = read(item["longitudinal"])
    test = item["test"]
    cap = sp.Rational(test["cap"])
    proof.claim(f"0 < {product(x, p)}", "norm_num")
    gram(proof, G, True)
    if test["status"] == "excluded":
        M = bound(x, p, G).at(cap)
        w = [_real(c) if c else None for c in map(sp.Rational, test["direction"])]
        q = _real(test["value"])
        proof.claim(f"{form(M, w)} = {q} ∧ {q} < 0", "norm_num")
    else:
        A = read(item["responses"][0]["transverse"])
        J = omega(A.rows // 2)
        gram(proof, A, True)
        gram(proof, cap * A - G, False)
        goals = []
        for i in range(A.rows):
            goals.append(f"{product(A.row(i), x)} = {_real(p[i])}")
            for j in range(i + 1, A.rows):
                goals.append(f"{product(A.row(i), (J * A).col(j))} = {_real(J[i, j])}")
        proof.claim(" ∧\n    ".join(goals), "norm_num")


def certificate(report):
    proof = Proof()
    if "train" in report["input"]:
        calibration(proof, report)
    for item in report.get("points", {}).values():
        check_point(proof, item)
    check(proof.claims, "Для Lean нужны уравнения подбора или точки с положительной энергией")
    return (
        "-- Compiled equalities and speed witnesses. The construction of the pencil is external.\n"
        "import PhysicsCAS.Atlas\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
