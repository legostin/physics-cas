"""Design transverse experiments on the continuum of compatible gauge laws."""

import json

import sympy as sp

from . import atlas, lab
from .atlas_completion import bound, omega
from .atlas_fit import excluded_loci
from .atlas_optics import derivatives, evaluate
from .causality_symbol import check, inertia, negative, pairing, strings
from .expressions import symbols
from .response_ball import constraints, design, initialize
from .uplift_system import encode, vector

FORMAT = "physics-cas/polar/1"


def ceiling(G, cap):
    """G ≤ cap*A iff X ≤ upper in the signed (E,-B) variables."""
    m = G.rows // 2
    R = G[:m, :m].inv()
    V = R * G[:m, m:]
    T = G[m:, m:] - G[m:, :m] * V
    return (cap * R).row_join(V).col_join(V.T.row_join(-T / cap))


def transverse(X):
    m = X.rows // 2
    W, T = X[:m, :m], -X[:m, m:]
    check(inertia(W)["positive"] == m)
    R = W.inv()
    A = R.row_join(-R * T).col_join((-T * R).row_join(W + T * R * T))
    J = omega(m)
    check(A == A.T and A * J * A == J)
    return A


def source(spec):
    if "upper" in spec:
        raw = spec["upper"]
        check(isinstance(raw, list) and len(raw) in (2, 4, 6, 8))
        D = sp.Matrix([vector(row, len(raw)) for row in raw])
        return D, None, {}
    model = spec["atlas"]
    check(isinstance(model, dict) and not {"points", "tests", "paths"} & set(model))
    xs, h, law = atlas.recover(model)
    check(h is not None, "Сначала определите общий радиальный закон")
    raw = {k: spec[k] for k in ("state", "cap") if k in spec}
    if "add_sqrt" in model:
        atlas.validate_root(xs, model | {"points": {"probe": raw}})
    x, p, G, cap, data = evaluate(xs, h, derivatives(xs, h), raw, excluded_loci(xs, model))
    run = bound(x, p, G)
    m = x.rows // 2
    u = p[:m, :].col_join(-x[m:, :])
    f = x[:m, :].col_join(p[m:, :])
    point = data | {"cap": str(cap), "drive": strings(u), "reply": strings(f)}
    return ceiling(G, cap), (run, cap, u, f), {"law": law, "background": point}


def menu_for(raw, m):
    if raw is None:
        return {f"e{i + 1}": sp.eye(2 * m)[:, i] for i in range(m)}
    check(isinstance(raw, dict) and 1 <= len(raw) <= 12)
    symbols(list(raw))
    menu = {k: sp.Matrix(vector(raw[k], 2 * m)) for k in sorted(raw)}
    check(all(any(u) for u in menu.values()), "Нужны ненулевые направления проб")
    return menu


def witness(X, D, physical, readings):
    check(negative(D - X) is None and all(X * u == y for u, y in readings))
    result = {"matrix": encode(X.tolist())}
    if physical:
        run, cap, u, f = physical
        A = transverse(X)
        check(X * u == f and A * run.x == run.p and negative(cap * A - run.G) is None)
        z = sp.Symbol("z")
        result.update(
            transverse=encode(A.tolist()),
            squared=str(sp.factor((A.inv() * run.G).charpoly(z).as_expr())),
        )
    return result


def study(spec):
    check(isinstance(spec, dict))
    keys = set(spec) - {"menu", "readings"}
    check(keys in ({"upper"}, {"atlas", "state"}, {"atlas", "state", "cap"}))
    D, physical, data = source(spec)
    n = D.rows
    check("menu" not in spec or spec["menu"] is not None)
    menu = menu_for(spec.get("menu"), n // 2)
    rows = spec.get("readings", [])
    check(isinstance(rows, list) and len(rows) <= 128)
    readings = []
    for r in rows:
        check(isinstance(r, dict) and set(r) == {"drive", "reply"})
        u, f = (sp.Matrix(vector(r[k], n)) for k in ("drive", "reply"))
        check(any(u), "Проба должна быть ненулевой")
        readings.append((u, f))
    report = {"format": FORMAT, "input": spec, **data, "upper": encode(D.tolist())}
    ball, bad = initialize(D)
    if physical:
        run, cap, u, f = physical
        if ball:
            ball, bad = ball.observe(u, f)
        # Compare two independent representations of the speed constraint.
        test, _ = run.solve(cap)
        check((ball is not None) == (test["status"] == "feasible"))
        if ball:
            check((ball.pairs == 0) == test["unique_even"])
        else:
            return report | {"status": "excluded", "conflict": test}
    if bad:
        return report | {"status": "excluded", "conflict": bad}
    trace = []
    for i, (u, f) in enumerate(readings):
        post, bad = ball.observe(u, f)
        trace.append(ball.forecast(u) | {"before": ball.pairs})
        if bad:
            return report | {
                "status": "conflict",
                "history": trace,
                "prior": constraints(ball),
                "conflict": {"index": i, **bad},
            }
        ball = post
    plan = design(ball, menu)
    forecasts = {k: {"drive": strings(u), **ball.forecast(u)} for k, u in menu.items()}
    report.update(history=trace, posterior=constraints(ball), plan=plan, predictions=forecasts)
    report["example"] = witness(ball.center, D, physical, readings)
    if ball.pairs == 0:
        return report | {"status": "identified"}
    if not plan["menu"][1]["probes"]:
        return report | {"status": "blind"}
    key = plan["menu"][1]["probes"][0]
    u = menu[key]
    ends = []
    for X in ball.endpoints(u):
        ends.append(
            witness(X, D, physical, readings)
            | {
                "reply": strings(X * u),
                "projection": str(pairing(u, X)),
            }
        )
    check(len(ends) == 2)
    return report | {"status": "open", "next": key, "extremes": ends}


def from_atlas(parent, data):
    check(isinstance(data, dict) and {"point"} <= set(data) <= {"point", "menu"})
    point = data["point"]
    check(isinstance(point, str) and point in parent.get("points", {}))
    spec = parent["input"]
    model = {k: v for k, v in spec.items() if k not in ("points", "paths", "tests")}
    request = {"atlas": model, **spec["points"][point]}
    if "menu" in data:
        request["menu"] = data["menu"]
    return study(request)


def observe(parent, data):
    check(parent["status"] in ("open", "blind", "identified"))
    check(isinstance(data, dict) and data and set(data) <= {"readings", "reply", "menu"})
    spec = parent["input"].copy()
    if "menu" in data:
        spec["menu"] = data["menu"]
    if "reply" in data:
        check("readings" not in data and "next" in parent)
        drive = parent["predictions"][parent["next"]]["drive"]
        rows = [{"drive": drive, "reply": data["reply"]}]
    else:
        rows = data.get("readings", [])
        check(isinstance(rows, list) and (rows or "readings" not in data))
    if rows:
        spec["readings"] = spec.get("readings", []) + rows
    return study(spec)


def simulate(parent, model):
    """Measure only the requested column from an independent local action."""
    from .atlas_optics import response
    from .causality import local_jet
    from .causality_ward import aligned

    check("next" in parent and "background" in parent and "system" in model)
    spec = model["input"]
    check(spec.get("aligned") and spec["dimension"] == 3)
    sys, density, variables, at = local_jet(spec)
    m = sys.m
    rec = parent["background"]
    check(len(rec["state"]) == 2 * m)
    x, p = (sp.Matrix(list(map(sp.Rational, rec[k]))) for k in ("state", "gradient"))
    G = sp.Matrix([list(map(sp.Rational, row)) for row in rec["longitudinal"]])
    check(
        sp.Matrix([at[v] for v in variables]) == aligned(sys, p[:m, :], x[m:, :]),
        "Для опыта нужен тот же фон",
    )
    check(p[:m, :].dot(x[:m, :]) - density.xreplace(at) == sp.Rational(rec["energy"]))
    gradient = sp.Matrix([density.diff(v).xreplace(at) for v in variables])
    check(gradient == aligned(sys, x[:m, :], -p[m:, :]))
    # F13 is -B2. Differentiation in these coordinates returns (D2, H2).
    order = model["system"]["order"]
    idx = [order.index(field + suffix) for suffix in ("2", "13") for field in sys.fields]
    X = sys.hessian.extract(idx, idx)
    check(
        response(G, transverse(X)).hessian == sys.hessian,
        "Не совпадает продольный закон или класс отклика",
    )
    drive = parent["predictions"][parent["next"]]["drive"]
    return observe(parent, {"reply": strings(X * sp.Matrix(vector(drive, 2 * m)))})


def audit(report):
    new = study(report["input"])
    check(lab.encode(report) == lab.encode(new), "Не воспроизводится расчёт polar")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Отклик", report["status"])
    if "conflict" in report:
        print("Противоречие", report["conflict"])
        return
    print("Свободных параметров", report["posterior"]["parameters"])
    print("Необходимо полных проб при свободном выборе", report["posterior"]["pairs"])
    for row in report["plan"]["menu"]:
        print("Бюджет", row["budget"], "пробы", row["probes"], "граница ошибки", row["error"])
    if "next" in report:
        key = report["next"]
        print("Следующая проба", key, report["predictions"][key]["drive"])
        print("Крайние ответы для проекции", [r["reply"] for r in report["extremes"]])


def main(argv):
    from . import polar_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "polar",
        "Восстановление и выбор поперечных измерений",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=polar_lean,
    )
