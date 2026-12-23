"""Two inclusions for an affine solution family and interval certificates for waves."""

import sympy as sp

from .extend_polynomial import check, fit
from .synthesis_lean import Proof, _dual, _linear, _real
from .uplift_lean import equations, uniqueness
from .uplift_system import Equation, matrix

LEMMAS = tuple(
    "Extend." + s
    for s in (
        "invisible",
        "margin",
        "tangent",
        "charges",
        "evenObstruction",
        "interval",
        "horizon",
        "gap",
        "fast",
        "angular",
    )
)


def conjunction(goals, tactics):
    if len(goals) == 1:
        return goals[0], tactics[0]
    return (
        " ∧\n    ".join(goals),
        "refine ⟨" + ", ".join(["?_"] * len(goals)) + "⟩\n  · " + "\n  · ".join(tactics),
    )


def family(proof, program, report):
    run = fit(program)
    if "conflict" in report:
        by_name = {row.kind: row for row in run.rows}
        w = report["conflict"]
        header, intro = equations([by_name[k] for k in w])
        proof.claim(
            header + "(0 : ℝ) = 1", intro + "\n  " + _dual([sp.Rational(v) for v in w.values()])
        )
        return
    size = len(run.terms)
    check(
        size <= 21 and len(run.rows) <= 60,
        "Сертификат семейства ограничен 21 коэффициентом и 60 уравнениями",
    )
    params = " ".join(f"z{i}" for i in range(len(run.kernel)))
    expressions = []
    for i, v in enumerate(run.particular):
        direction = [w[i] for w in run.kernel]
        expressions.append(f"({_real(v)} + {_linear(direction)})")
    goals = []
    for row in run.rows:
        lhs = " + ".join(f"{_real(c)}*{e}" for c, e in zip(row.row, expressions, strict=True) if c)
        goals.append(f"({lhs or '(0 : ℝ)'}) = {_real(row.rhs)}")
    goal, steps = conjunction(goals, ["ring"] * len(goals))
    if params:
        goal = f"∀ {params} : ℝ, " + goal
        steps = f"intro {params}\n  " + steps
    proof.claim(goal, steps)
    tab = matrix(run.rows)[:, :-1]
    ids = tab.T.rref()[1]
    pivots = tab.rref()[1]
    if ids:
        rows = [run.rows[i] for i in ids]
        header, intro = equations(rows)
        inv = tab.extract(ids, pivots).inv()
        reduced = inv * tab[list(ids), :]
        goals = []
        for i, j in enumerate(pivots):
            coeff = [-v if k != j else 0 for k, v in enumerate(reduced.row(i))]
            goals.append(f"z{j} = {_real(run.particular[j])} + ({_linear(coeff)})")
        goal, steps = conjunction(goals, [_dual(w) for w in inv.tolist()])
        proof.claim(header + goal, intro + "\n  " + steps)
    if run.kernel:
        rows = [
            Equation("probe", tuple(map(sp.Rational, r["weights"])), sp.S.Zero)
            for r in report["probes"]
        ]
        uniqueness(proof, rows, [sp.S.Zero] * len(rows))


def waves(proof, params, item):
    low, high = map(_real, item["interval"]["t_bounds"])
    A, U = map(_real, (params["A"], params["U"]))
    t = _real(item["interval"]["t"])
    proof.claim(
        f"{high} < {A} ∧ 0 < {U}-{A}+{low} ∧ {A}+{U} ≤ 6 ∧ {low} ≤ {t} ∧ {t} ≤ {high}", "norm_num"
    )
    for law in item["actions"]:
        rho = _real(law["rho"])
        speed = _real(law["fibre_speed_squared"])
        proof.claim(
            f"∀ t : ℝ, {low} ≤ t → t ≤ {high} → 0 < Extend.stiffness {A} {U} {rho} t",
            "intro t h1 h2\n  exact Extend.interval (by norm_num) (by norm_num) "
            "(by norm_num [Extend.stiffness]) (by norm_num [Extend.stiffness]) h1 h2",
        )
        proof.claim(f"{speed}*({A}-{t})*{rho}={t} ∧ (2 < {t} → 8 < {speed})", "norm_num")


def certificate(report):
    proof = Proof()
    if "extension" in report:
        family(proof, report["input"], report["extension"])
    else:
        data = report["circle"]
        if data["status"] == "matter_excluded":
            q, l = map(_real, (data["patch"]["q"], data["patch"]["lambda"]))
            (_, c), (h, _) = data["interval"]["horizons"]
            proof.claim(f"6 ≤ 12*{l}/({q}*{_real(c)}^4)-6*{l}/({q}*{_real(h)}^4)", "norm_num")
        else:
            check(
                "actions" in data,
                "Для сертификата extend нужно найденное действие или запрет по материи",
            )
            family(proof, data["program"], data["family"])
            params = data["parameters"]
            waves(proof, params, data)
            for test in report.get("transfer", []):
                if test["status"] == "positive_superluminal":
                    waves(proof, params, test)
                elif test["status"] in ("electric_failure", "magnetic_failure"):
                    t = _real(test["interval"]["t"])
                    A, U = map(_real, (params["A"], params["U"]))
                    proof.claim(f"{A} ≤ {t} ∨ {U}-{A}+{t} ≤ 0", "norm_num")
                else:
                    raise ValueError("Перенос не сертифицирован")
    return (
        "-- Algebra after compilation. Root isolation and differential geometry are external.\n"
        "import PhysicsCAS.Extend\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
