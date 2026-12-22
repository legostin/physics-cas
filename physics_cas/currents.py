"""From chiral field content and a mass law to candidate long-range forces."""

from itertools import combinations

import sympy as sp

from . import anomalies, mediators, screening
from .bands import ONE, ZERO
from .exchange import FORMAT, Run, _table
from .expressions import Expressions, symbols
from .materials import compile_materials
from .matter import read_charges
from .quadratic_lean import QuadraticProof
from .synthesis import vector


def _mass(spec, channels):
    if spec is None:
        return sp.zeros(len(channels), 0), None, [None], []
    if not isinstance(spec, dict) or set(spec) - {
        "fields",
        "mass",
        "parameter",
        "samples",
        "thresholds",
    }:
        raise ValueError("Проверьте поля таблицы scalar")
    fields = symbols(spec.get("fields"))
    if not 1 <= len(fields) <= 4:
        raise ValueError("Нужно от одного до четырёх скалярных направлений")
    x = symbols([spec["parameter"]])[0] if "parameter" in spec else None
    if x is None and ("samples" in spec or "thresholds" in spec):
        raise ValueError("Для samples или thresholds требуется parameter")
    features = symbols(channels)
    env = Expressions((*fields, *features, *(() if x is None else (x,))))
    mass = env.parse(spec.get("mass"))
    zero = dict.fromkeys(fields, ZERO)
    if env.nonzero or sp.expand(mass.xreplace(zero) - 1):
        raise ValueError("Нужна полиномиальная масса, нормированная на единицу в нуле")
    # At unit background mass the ordinary and logarithmic derivatives coincide.
    slopes = [sp.expand(mass.diff(f).xreplace(zero)) for f in fields]
    a = sp.Matrix([[q.diff(c) for q in slopes] for c in features])
    if any(sp.expand(e) for e in a.T * sp.Matrix(features) - sp.Matrix(slopes)) or any(
        z.free_symbols - ({x} if x is not None else set()) for z in a
    ):
        raise ValueError("Производные массы должны быть линейны по свойствам вещества")
    if x is not None and any(sp.degree(f, x) > 6 for f in a):
        raise ValueError("Степень по параметру не должна превышать 6")
    samples = Expressions(()).vector(spec.get("samples", ["0"])) if x is not None else [None]
    thresholds = Expressions(()).vector(spec.get("thresholds", []))
    if (
        not 1 <= len(samples) <= 12
        or len(set(samples)) != len(samples)
        or len(thresholds) > 6
        or any(v <= 0 for v in thresholds)
        or len(set(thresholds)) != len(thresholds)
    ):
        raise ValueError("Проверьте список точек и положительных порогов")
    return a, x, samples, thresholds


def _bodies(data, channels):
    raw = data.get("composition")
    names = [s for s, _ in _table(raw, "composition", 40)]
    symbols(names)
    if not names:
        raise ValueError("Задайте составы для прогноза")
    refs = {}
    entries = {}
    for key, row in raw.items():
        if not isinstance(row, dict):
            raise TypeError("Для каждого тела нужна таблица свойств")
        entries[key] = dict(row)
        for channel, v in row.items():
            if isinstance(v, str) and v.startswith("@"):
                refs[key, channel] = v[1:]
    if "materials" in data or refs:
        needed = sorted({k for _, k in refs})
        if not needed:
            raise ValueError("Задайте ссылки @имя на материалы")
        table = compile_materials(data.get("materials"), needed)
        for (name, channel), ref in refs.items():
            if ref not in table:
                raise ValueError("Неизвестный материал " + ref)
            entries[name][channel] = "0"
    charges = read_charges(entries, channels, names, {})
    for (name, channel), ref in refs.items():
        values = list(charges[name])
        values[channels.index(channel)] = table[ref][needed.index(channel)]
        charges[name] = tuple(values)
    return charges


def _experiment(data, charges, s, v, proof):
    # Disjoint coordinates keep scalar and vector charges independent.
    # Each physical mode is confined to its own block.
    active = {
        "scalar": [f"s{i}" for i in range(s.cols)],
        "vector": [f"v{i}" for i in range(v.cols)],
    }
    active = {k: lst for k, lst in active.items() if lst}
    if not active:
        if data.get("mediators", {}) != {}:
            raise ValueError("Ветвь без видимого тока поддерживает только проверку фона")
        readings = _readings(data, charges)
        if not readings:
            raise ValueError("Нужны наблюдения")
        return {
            "status": "NO_VISIBLE_CURRENT",
            "baseline_compatible": all(r.lo <= r.base <= r.hi for r in readings),
            "predictions": {r.name: str(r.base) for r in readings},
        }
    block = s.row_join(v)
    names = [name for group in active.values() for name in group]
    composition = {}
    compiled = {}
    for name, q in charges.items():
        row = sp.Matrix(q).T * block
        compiled[name] = tuple(row)
        composition[name] = dict(zip(names, vector(row), strict=True))
    config = data.get("mediators", {})
    if not isinstance(config, dict) or "sectors" in config:
        raise ValueError("В currents секторы определяются зарядами")
    case = {
        k: data[k] for k in ("observations", "probes", "conjugates", "source_ranges") if k in data
    }
    case.update(
        channels=names, composition=composition, mediators={**config, "sectors": list(active)}
    )
    run = mediators.solve(case, active=active, proof=proof, compiled=compiled)
    return {
        "charges": composition,
        "coordinates": active,
        **{
            k: run.report[k]
            for k in ("mediators", "design", "sparse", "compiled")
            if k in run.report
        },
    }


def _readings(data, charges):
    if set(data).intersection({"source_ranges", "probes"}) or set(
        data.get("mediators", {})
    ).intersection({"strength", "target"}):
        raise ValueError("Символьные интервалы требуют фиксированных составов и исходных полос")
    bodies = dict(charges)
    parity = dict.fromkeys(bodies, ONE)
    for name, base in _table(data.get("conjugates", {}), "conjugates", 40):
        symbols([name])
        if name in bodies or base not in charges:
            raise ValueError("Проверьте сопряжённые тела")
        bodies[name] = bodies[base]
        parity[name] = -ONE
    return [
        mediators._parse(k, v, bodies, parity, ("scalar", "vector"))
        for k, v in _table(data.get("observations"), "observations", 24)
    ]


def solve(data):
    if set(data) - {
        "currents",
        "scalar",
        "channels",
        "composition",
        "materials",
        "observations",
        "mediators",
        "probes",
        "conjugates",
        "source_ranges",
    }:
        raise ValueError("Проверьте входные поля currents")
    channels = data.get("channels")
    if not 1 <= len(symbols(channels)) <= 8:
        raise ValueError("Нужно от одного до восьми свойств вещества")
    spec = data["currents"]
    if not isinstance(spec, dict) or set(spec) - {
        "fermions",
        "vertices",
        "vector",
        "operators",
        "insertions",
        "degree",
    }:
        raise ValueError("Проверьте описание токов")
    proof = QuadraticProof()
    report, images = anomalies.derive(spec, channels, proof)
    report["contrasts"] = []
    for (i, a), (j, b) in combinations(enumerate(report["branches"]), 2):
        if a["image"] != b["image"]:
            continue
        diff = [
            k for k, item in a["operators"].items() if b["operators"][k]["degree"] != item["degree"]
        ]
        report["contrasts"].append({"branches": [i, j], "different_degrees": diff})
    s, x, samples, thresholds = _mass(data.get("scalar"), channels)
    out = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "input": data,
        "channels": channels,
        "currents": report,
        "scalar_map": [vector(row) for row in s.T.tolist()],
        "images": [],
    }
    charges = _bodies(data, channels) if "composition" in data else {}
    if charges:
        out["bodies"] = {name: vector(row) for name, row in charges.items()}
    if "observations" not in data and (
        thresholds or set(data).intersection({"mediators", "probes", "source_ranges", "conjugates"})
    ):
        raise ValueError("Нет наблюдений")
    if not charges and set(data).intersection({"materials", "observations"}):
        raise ValueError("Для наблюдений и материалов нужны составы")
    if len(images) * len(samples) > 32:
        raise ValueError("Слишком много сочетаний проекций и образцов")
    for v in images:
        model = {
            "vector_map": [vector(row) for row in v.T.tolist()],
            "matching": screening.matching(s, v, x),
        }
        if charges:
            body = sp.Matrix(list(charges.values()))
            model["body_matching"] = screening.matching(body * s, body * v, x)
        if "observations" in data:
            model["samples"] = []
            for t in samples:
                evaluated = s.subs(x, t) if x is not None else s
                sample = _experiment(data, charges, evaluated, v, proof)
                model["samples"].append({"parameter": None if t is None else str(t), **sample})
        if thresholds:
            model["windows"] = screening.windows(
                _readings(data, charges), s, v, x, thresholds, proof
            )
        out["images"].append(model)
    return Run(out, proof)


def _interval(cell):
    def display(side, infinity):
        end = cell[side]
        if end is None:
            return infinity
        lo, hi = map(sp.Rational, end["isolate"])
        return str(lo) if lo == hi else "≈" + str(sp.N((lo + hi) / 2, 9))

    if cell["lower"] and cell["lower"] == cell["upper"]:
        return "{" + display("lower", "") + "}"
    left = "[" if cell["lower"] else "("
    right = "]" if cell["upper"] else ")"
    return left + display("lower", "−∞") + ", " + display("upper", "∞") + right


def summary(report):
    current = report["currents"]
    print("Токи ·", current["status"], "· проекция", current["projection_status"])
    print("Фермионы ·", *current["species"])
    if chart := current["chart"]:
        print("Базис ·", chart["basis"])
        print(f"  z0 = ({chart['numerator']}) / ({chart['denominator']})")
        print("  При нулевых поперечных параметрах z0 произволен. Ниже даны отдельные сечения.")
    for i, b in enumerate(current["branches"]):
        print(
            "Ветвь", i, "· заряды", b["lifts"], "· невидимые", b["invisible"], "· образ", b["image"]
        )
        if b["operators"]:
            print("  Число вставок ·", {k: r["degree"] for k, r in b["operators"].items()})
    for i, r in enumerate(report["images"]):
        print("Образ", i, "·", report["channels"], r["vector_map"])
        for cell in r.get("samples", []):
            fit = cell.get("mediators", cell)
            print("  ", cell["parameter"], fit["status"], fit.get("upper", ""))
        for level, window in r.get("windows", {}).items():
            print("  ", level, "·", " ∪ ".join(map(_interval, window["intervals"])) or "∅")
