"""Lean checks for compiled response bounds, observations and separators."""

import sympy as sp

from .atlas_completion import omega
from .atlas_lean import product, read
from .causality_lean import form, gram
from .causality_symbol import check
from .synthesis_lean import Proof, _real

LEMMAS = tuple("Polar." + k for k in ("ellipsoid", "endpoint", "minimax", "circle", "spectrum"))


def col(raw):
    return sp.Matrix(list(map(sp.Rational, raw)))


def certificate(report):
    proof = Proof()
    D = read(report["upper"])
    J = omega(D.rows // 2)
    rows = report["input"].get("readings", [])
    if "background" in report:
        rows = [report["background"], *rows]
    check(len(rows) <= 32, "Для Lean используйте до 32 проб вместе с фоном")
    if report["status"] == "excluded":
        raise ValueError("Для исходного запрета используйте проверку atlas")
    if report["status"] == "conflict":
        C = read(report["prior"]["radius"])
        rec = report["history"][-1]
        y = col(rows[-1]["reply"]) - col(rec["mean"])
        w = col(report["conflict"]["direction"])
        args = [_real(x) if x else None for x in w]
        q = _real(report["conflict"]["value"])
        expr = f"{_real(rec['scale'])} * ({form(C, args)}) - ({product(w, y)})^2"
        proof.claim(f"{expr} = {q} ∧ {q} < 0", "norm_num")
        gram(proof, C, False)
    else:
        C = read(report["posterior"]["radius"])
        gram(proof, C, False)
        for item in report.get("extremes", [report["example"]]):
            X = read(item["matrix"])
            gram(proof, D - X, False)
            goals = []
            for i in range(D.rows):
                for j in range(i, D.rows):
                    goals.append(f"{product(X.row(i), J.col(j))} = {product(X.row(j), J.col(i))}")
                for row in rows:
                    goals.append(
                        f"{product(X.row(i), col(row['drive']))} = {_real(row['reply'][i])}"
                    )
            if "reply" in item:
                u = col(report["predictions"][report["next"]]["drive"])
                for i in range(D.rows):
                    goals.append(f"{product(X.row(i), u)} = {_real(item['reply'][i])}")
                goals.append(f"{product(u, col(item['reply']))} = {_real(item['projection'])}")
            proof.claim(" ∧\n    ".join(goals), "norm_num")
    return (
        "-- Rational witnesses for the compiled response problem. The reduction is external.\n"
        "import PhysicsCAS.Polar\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
