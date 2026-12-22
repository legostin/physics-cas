"""Generate and discriminate integral laws between two unknown response curves."""

from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from .exchange import FORMAT, Run
from .expressions import symbols
from .layered import _number, _row
from .probes import _list
from .relation_fit import Band, fit
from .scale_laws import Observation, generate


def _read(spec):
    if not isinstance(spec, dict) or not {"width", "readings"} <= set(spec) <= {
        "width",
        "depth",
        "averages",
        "denominator",
        "readings",
        "holdout",
        "queries",
        "challenge",
        "poles",
        "replications",
        "envelope",
    }:
        raise ValueError("Проверьте поля relations")
    width = Q(_number(spec["width"]))
    if width <= 0:
        raise ValueError("Нужна положительная ширина")

    def limit(key, default, low, high):
        v = spec.get(key, default)
        if type(v) is not int or not low <= v <= high:
            raise ValueError(f"Проверьте {key}")
        return v

    laws = list(
        generate(limit("denominator", 3, 1, 8), limit("averages", 3, 0, 5), limit("depth", 2, 0, 6))
    )
    if len(laws) > 128:
        raise ValueError("Грамматика порождает больше 128 вариантов")

    def obs(raw):
        if raw[0] not in ("F", "A"):
            raise ValueError("Укажите F или A")
        x = None if raw[1] == "slope" else Q(_number(raw[1]))
        if x is not None and not 0 <= x <= width:
            raise ValueError("Аргумент вне отрезка")
        return Observation(raw[0] == "A", x)

    training = _list(spec["readings"], 1, 32)
    extra = _list(spec.get("holdout", []), 0, 12)
    challenge = _list(spec.get("challenge", []), 0, 12)
    count = 0
    for r in training + extra + challenge:
        if len(_list(r, 4, 5)) == 5:
            count = len(_list(r[4], 1, 16))

    def reading(r):
        offsets = tuple(map(Q, _row(r[4], count))) if len(r) == 5 else (Q(0),) * count
        lo, hi = map(Q, _row(r[2:4], 2))
        if lo > hi:
            raise ValueError("Перепутаны границы")
        return Band(obs(r), lo, hi, offsets)

    queries = []
    for r in _list(spec.get("queries", []), 0, 6):
        _list(r, 3, 3)
        error = Q(_number(r[2]))
        if error < 0:
            raise ValueError("Отрицательная ошибка")
        queries.append((obs(r), error))
    bank = []
    if "poles" in spec:
        for template in _list(spec["poles"], 1, 16):
            poles = [tuple(map(Q, _row(p, 2))) for p in _list(template, 1, 8)]
            if min(min(a, m) for a, m in poles) <= 0:
                raise ValueError("Нужны положительные амплитуды и массы")
            total = sum(a for a, _ in poles)
            bank.append([(a / total, 1 / m**2) for a, m in poles])
        if count and len(bank) != count:
            raise ValueError("Число профилей отличается от числа шаблонов")
    trials = spec.get("replications", {})
    if not isinstance(trials, dict) or len(trials) > 6:
        raise ValueError("Нужно не более шести таблиц проверки")
    symbols(list(trials))
    repeats = {
        key: [reading(_list(r, 4, 4 + int(bool(count)))) for r in _list(rows, 1, 12)]
        for key, rows in sorted(trials.items())
    }
    return (
        width,
        laws,
        list(map(reading, training)),
        list(map(reading, extra)),
        queries,
        list(map(reading, challenge)),
        bank,
        repeats,
    )


def _analytic(law, readings, bank):
    """Try physical templates separately, without blending their parameters."""
    fits = []
    for i, template in enumerate(bank):
        predictions = []
        failed = []
        for j, r in enumerate(readings):
            x = r.observation.x

            def response(u, r=r, x=x):
                if r.observation.target:
                    return u if x is None else 1 / (1 + x * u)
                return law.source(u, x)

            value = sum(w * response(u) for w, u in template)
            offset = r.offsets[i] if r.offsets else Q(0)
            if not r.low <= value - offset <= r.high:
                failed.append(j)
            predictions.append(str(value))
        fits.append({"template": i, "predictions": predictions, "failed": failed})
    return fits


def _envelope(law, config, lower, readings):
    """Secant bound on any normalized positive mixture, with no pole count limit."""
    a, b, extent = config
    mean = max(a, lower * law.moment(1))
    tests = []
    for j, r in enumerate(readings):
        x = r.observation.x
        if r.observation.target or not x or x >= extent * law.scale or any(r.offsets):
            continue
        left, right = law.source(a, x), law.source(b, x)
        beta = (left - right) / (b - a)
        alpha = left + beta * a
        if beta <= 0:
            raise ArithmeticError("Нарушена монотонность отклика")
        upper = alpha - beta * mean
        tests.append(
            {
                "index": j,
                "x": str(x),
                "alpha": str(alpha),
                "beta": str(beta),
                "upper": str(upper),
                "minimum": str(r.low),
                "excluded": upper < r.low,
                "slope_cap": str((alpha - r.low) / (beta * law.moment(1))),
            }
        )
    return {
        "interval": [str(a), str(b)],
        "slope_floor": str(lower),
        "mean_floor": str(mean),
        "slope_excluded": mean > b,
        "tests": tests,
    }


def _plan(width, laws, readings, queries, record, solver):
    """Find a smallest menu separating every pair that the full menu can."""
    pairs = list(combinations(laws, 2))
    if len(pairs) > 28:
        raise ValueError("Для планирования оставьте не более восьми неисключённых законов")
    if not pairs:
        return {"status": "NO_PAIRS", "tests": []}

    tests = []
    ids = {p: i for i, p in enumerate(pairs)}

    def check(pair, subset):
        selected = [queries[i] for i in subset]
        result = solver(width, pair, readings, selected)
        tests.append({"pair": ids[pair], "queries": list(subset), "fit": result})
        record(result, pair, readings, selected)
        return result["status"]

    full = tuple(range(len(queries)))
    status = {p: check(p, full) for p in pairs}
    split = [p for p in pairs if status[p] == "EXCLUDED"]
    ambiguous = [ids[p] for p in pairs if status[p] == "WITNESS"]
    missed = [ids[p] for p in pairs if status[p] == "UNRESOLVED"]
    best = full if split else ()
    unknown = []
    if split:
        for k in range(1, len(full)):
            for subset in combinations(full, k):
                pending = False
                for pair in split:
                    answer = check(pair, subset)
                    if answer == "WITNESS":
                        break
                    if answer == "UNRESOLVED":
                        pending = True
                else:
                    if pending:
                        unknown.append(list(subset))
                    else:
                        best = subset
                        break
            if best != full:
                break
    return {
        "status": "UNRESOLVED" if missed else "PARTIAL" if ambiguous else "SEPARATED",
        "pairs": [[a.name(), b.name()] for a, b in pairs],
        "separated": [ids[p] for p in split],
        "overlap": ambiguous,
        "unknown": missed,
        "plan": list(best),
        "pending": unknown,
        "minimal": not missed and not any(len(s) < len(best) for s in unknown),
        "tests": tests,
    }


def search(spec, record=lambda *args: None, *, solver=fit):
    width, laws, training, extra, queries, challenge, bank, repeats = _read(spec)
    results = {}
    remaining = []
    for law in laws:
        initial = solver(width, [law], training)
        record(initial, [law], training, [])
        model = {"law": law.describe(), "train": initial}
        last = initial
        if initial["status"] != "EXCLUDED" and extra:
            last = solver(width, [law], training + extra)
            record(last, [law], training + extra, [])
            model["joint"] = last
        results[law.name()] = model
        if last["status"] != "EXCLUDED":
            remaining.append(law)
    unresolved = [
        law.name()
        for law in remaining
        if results[law.name()].get("joint", results[law.name()]["train"])["status"] == "UNRESOLVED"
    ]
    out = {
        "programs": results,
        "remaining": [law.name() for law in remaining],
        "unresolved": unresolved,
    }
    if queries:
        plan = _plan(width, remaining, training + extra, queries, record, solver)
        if unresolved:
            plan["minimal"] = False
            plan["status"] = "UNRESOLVED"
        out["design"] = plan
    if challenge:
        validation = {}
        for law in remaining:
            result = solver(width, [law], training + extra + challenge)
            record(result, [law], training + extra + challenge, [])
            validation[law.name()] = result
        out["challenge"] = validation
    all_rows = training + extra + challenge
    if "envelope" in spec:
        low, high, extent = map(Q, _row(spec["envelope"], 3))
        slopes = [
            r.low
            for r in all_rows
            if r.observation == Observation(False, None) and not any(r.offsets)
        ]
        if not 0 < low < high or not 0 < extent <= width or not slopes:
            raise ValueError("Проверьте диапазон масс, область и несмещённый наклон F")
        config = (1 / high**2, 1 / low**2, extent)
        out["envelope"] = {}
        for law in remaining:
            series = {}
            for key, rows in [("base", all_rows), *repeats.items()]:
                if key in series:
                    raise ValueError("Имя base занято")
                result = _envelope(law, config, max(slopes), rows)
                series[key] = result
                record({"status": "SECANT", **result}, [law], rows, [])
            out["envelope"][law.name()] = series
    if bank:
        analytic = {}
        for law in remaining:
            fits = _analytic(law, all_rows, bank)
            analytic[law.name()] = fits
            for candidate in fits:
                if not candidate["failed"]:
                    if challenge and validation[law.name()]["status"] == "EXCLUDED":
                        raise ArithmeticError("Противоречие с аналитическим примером")
                    record(
                        {"status": "ANALYTIC", **candidate},
                        [law],
                        all_rows,
                        bank[candidate["template"]],
                    )
                    break
        out["analytic"] = analytic
    if repeats:
        out["replications"] = {}
        for key, new in repeats.items():
            trial = {}
            for law in remaining:
                name = law.name()
                if challenge and validation[name]["status"] == "EXCLUDED":
                    continue
                result = solver(width, [law], all_rows + new)
                record(result, [law], all_rows + new, [])
                trial[name] = {"refit": result}
                if bank:
                    frozen = []
                    for old, r in zip(analytic[name], _analytic(law, new, bank), strict=True):
                        if old["failed"]:
                            continue
                        frozen.append(r)
                        if not r["failed"] and result["status"] == "EXCLUDED":
                            raise ArithmeticError("Противоречие при повторной проверке")
                        record({"status": "ANALYTIC", **r}, [law], new, bank[r["template"]])
                    trial[name]["frozen"] = frozen
            out["replications"][key] = trial
    return out


def solve(data):
    from .relation_lean import RelationProof

    proof = RelationProof()
    out = search(data["relations"], proof.record)
    return Run({"format": FORMAT, "input": data, "sympy": sp.__version__, "relations": out}, proof)


def summary(report):
    out = report["relations"]
    print("Проверено законов", len(out["programs"]))
    print("Совместимы", [k for k in out["remaining"] if k not in out["unresolved"]])
    if out["unresolved"]:
        print("Остаются открытыми", out["unresolved"])
    if "design" in out:
        design = out["design"]
        print("План", design["status"], design.get("plan", []))
        for i in design.get("overlap", []):
            print("Общий исход", design["pairs"][i])
    if "challenge" in out:
        for name, result in out["challenge"].items():
            print("Дополнительная проверка", name, result["status"])
    for name, tests in out.get("analytic", {}).items():
        print("Аналитические примеры", name, [t["template"] for t in tests if not t["failed"]])
    for key, trial in out.get("replications", {}).items():
        print(key, {name: v["refit"]["status"] for name, v in trial.items()})
