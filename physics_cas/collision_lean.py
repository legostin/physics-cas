"""Check timing calibration and the compiled identification system in Lean."""

import sympy as sp

from . import collision
from .atlas_lean import product
from .collision_series import check
from .synthesis_lean import Proof, _dual, _real
from .uplift_lean import equations, uniqueness
from .uplift_system import Equation, matrix

LEMMAS = tuple(
    "Collision." + name
    for name in (
        "split",
        "flux",
        "moment",
        "cascade",
        "separate",
        "recover",
        "sixth",
        "below",
        "above",
    )
)


def certificate(report):
    proof = Proof()
    fresh, rows = collision.run(report["input"])
    check(report == fresh)
    n = len(report["basis"])
    check(1 <= n <= 16 and len(rows) <= 48, "Для Lean нужны от 1 до 16 мод и до 48 наблюдений")
    for data, row in zip(report["input"].get("readings", []), report["calibration"], strict=True):
        c, b, y, x = map(
            _real, (row["factor"], row["cascade"], data["delay"], row["reading"]["value"])
        )
        proof.claim(f"0 < {c} ∧ {y} = {c} * ({x} + {b})", "norm_num")
    if report["status"] == "conflict":
        used = {r.kind: r for r in rows}
        w = report["contradiction"]
        header, intro = equations([used[k] for k in w])
        proof.claim(
            header + "(0 : ℝ) = 1", intro + "\n  " + _dual(list(map(sp.Rational, w.values())))
        )
    else:
        answer = list(map(sp.Rational, report["offset"]))
        if rows:
            proof.claim(
                " ∧\n    ".join(f"{product(r.row, answer)} = {_real(r.rhs)}" for r in rows),
                "norm_num",
            )
        for p in report["plan"]:
            line = tuple(map(sp.Rational, p["weights"]))
            rows.append(Equation("plan", line, collision.dot(line, answer)))
        if rows:
            idx = matrix(rows)[:, :-1].T.rref()[1]
            independent = [rows[i] for i in idx]
            M = matrix(independent)[:, :-1]
            if len(idx) == n:
                uniqueness(proof, independent, answer)
            if report["plan"]:
                inverse = M[:, list(M.rref()[1])].inv()
                unit = M[:, list(M.rref()[1])]
                proof.claim(
                    " ∧\n    ".join(
                        f"{product(inverse.row(i), unit.col(j))} = {_real(int(i == j))}"
                        for i in range(unit.rows)
                        for j in range(unit.cols)
                    ),
                    "norm_num",
                )
    check(proof.claims, "Нет скалярных уравнений для Lean")
    return (
        "-- Compiled delay scales, offsets and rows. PDE reduction is external.\n"
        "import PhysicsCAS.Collision\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
