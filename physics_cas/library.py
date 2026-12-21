"""Compile a finite library of vector laws, observations and possible probes."""

from dataclasses import dataclass
from itertools import combinations, product
from math import prod

import sympy as sp

from .bands import Band, rational
from .expressions import Expressions, symbols
from .identities import Flow, State, Unresolved


def _table(value, allowed=None):
    if not isinstance(value, dict):
        raise TypeError("Ожидалась таблица")
    if allowed is not None and not set(value) <= set(allowed):
        raise ValueError("Неизвестные поля: " + ", ".join(sorted(set(value) - set(allowed))))
    return value


def _tables(data, name):
    values = data.get(name, [])
    if not isinstance(values, list):
        raise TypeError(f"Ожидался список таблиц {name}")
    return values


def _number(x):
    return rational(Expressions(()).parse(x))


def _vector(env, outputs, mapping):
    _table(mapping, outputs)
    return tuple(env.parse(mapping.get(name, "0")) for name in outputs)


def _terms(data, env, outputs):
    for term in _tables(data, "term"):
        _table(term, ("name", "vector", "powers"))
        name = term.get("name")
        symbols([name])
        base = _vector(env, outputs, term.get("vector"))
        powers = _table(term.get("powers", {}), env.scope)
        # Sorting makes table order immaterial, including after JSON replay.
        axes = sorted(powers)
        for key in axes:
            p = powers[key]
            if (
                not isinstance(p, list)
                or not p
                or any(type(n) is not int or not -12 <= n <= 12 for n in p)
                or len(set(p)) != len(p)
            ):
                raise ValueError("Степени должны быть разными целыми числами от -12 до 12")
        if prod(len(p) for p in powers.values()) > 16:
            raise Unresolved("Библиотека превышает 16 слагаемых")
        for exps in product(*(powers[k] for k in axes)):
            suffix = ""
            factor = sp.S.One
            for k, n in zip(axes, exps):
                factor *= env.parse(f"{k}^({n})")
                suffix += f"_{k}" + ("m" if n < 0 else "p") + str(abs(n))
            yield name + suffix, tuple(factor * e for e in base)


@dataclass(frozen=True)
class Probe:
    name: str
    row: tuple
    offset: sp.Rational
    tolerance: sp.Rational


@dataclass(frozen=True)
class Library:
    state: State
    outputs: tuple
    names: tuple
    baseline: tuple
    terms: tuple
    guards: tuple
    bands: tuple
    labels: tuple
    probes: tuple
    structural_kernel: tuple
    conserved: tuple

    def rates(self, point):
        return tuple(
            base + sum(c * v[i] for c, v in zip(point, self.terms, strict=True))
            for i, base in enumerate(self.baseline)
        )


def compile_library(data):
    _table(
        data,
        (
            "kind",
            "variables",
            "parameters",
            "outputs",
            "radius",
            "baseline",
            "conserve",
            "term",
            "observation",
            "probe",
            "target",
            "levels",
            "pair_scan",
        ),
    )
    kind = data.get("kind")
    if kind not in ("flow", "response"):
        raise ValueError("kind должен быть flow или response")
    xs = symbols(data.get("variables"))
    ps = symbols(data.get("parameters", []))
    radius = symbols(data.get("radius", []))
    if not xs or not set(radius) <= set(xs):
        raise ValueError("Проверьте переменные и радиус")
    env = Expressions(xs + ps, radius)
    state = State(xs, env.radius2)
    if kind == "flow":
        if "outputs" in data:
            raise ValueError("Выходы потока определены переменными состояния")
        outputs = tuple(map(str, xs))
    else:
        if "conserve" in data:
            raise ValueError("Условие сохранения требует потока")
        outputs = tuple(map(str, symbols(data.get("outputs"))))
        if not outputs:
            raise ValueError("Нужен хотя бы один выход")
    baseline = _vector(env, outputs, data.get("baseline", {}))
    names, terms = [], []
    for name, vector in _terms(data, env, outputs):
        if len(names) >= 16:
            raise Unresolved("Библиотека превышает 16 слагаемых")
        if all(state.zero(v) for v in vector):
            raise ValueError("Нулевое слагаемое в библиотеке")
        names.append(name)
        terms.append(vector)
    if not names:
        raise ValueError("Нужна хотя бы одна таблица term")
    if "target" in data and data["target"] not in names:
        raise ValueError("Неизвестный целевой коэффициент")
    coefficients = symbols(names)
    if set(names) & set(env.scope):
        raise ValueError("Имя коэффициента занято")
    corrections = tuple(
        sum(c * v[i] for c, v in zip(coefficients, terms)) for i in range(len(outputs))
    )
    # Constant coefficients must work for ALL states and probe parameters.
    algebra = State(xs + ps, env.radius2)
    structure, _ = algebra.matrix(corrections, coefficients)
    kernel = tuple(tuple(v) for v in structure.nullspace())
    conserved = env.vector(data.get("conserve", []))
    guards = tuple(sorted(env.nonzero, key=str))
    if any(algebra.zero(g) for g in guards):
        raise ValueError("Пустая область определения")
    bands, labels, probes = [], [], []
    if conserved:
        flow = Flow(state, tuple(a + b for a, b in zip(baseline, corrections)))
        for idx, expr in enumerate(conserved, 1):
            A, b = algebra.matrix([flow.derivative(expr)], coefficients)
            for j in range(A.rows):
                bands.append(Band(tuple(A.row(j)), b[j], b[j]))
                labels.append(f"identity{idx}_{j + 1}")
    levels = _table(data.get("levels", {}))
    symbols(list(levels))
    if levels and (
        len(levels) > 64
        or any(set(_table(level)) != set(map(str, xs + ps)) for level in levels.values())
    ):
        raise ValueError("Таблица levels должна содержать полные точки")
    scan = []
    if "pair_scan" in data:
        settings = _table(data["pair_scan"], ("output", "tolerance"))
        if not 2 <= len(levels) <= 11:
            raise ValueError("Для pair_scan нужны от 2 до 11 точек")
        for a, b in combinations(sorted(levels), 2):
            scan.append({**settings, "name": f"{a}-{b}", "pair": [a, b]})
    for group in ("observation", "probe"):
        for item in [*_tables(data, group), *(scan if group == "probe" else [])]:
            extra = ("value", "interval") if group == "observation" else ("tolerance",)
            _table(item, ("name", "at", "pair", "output", *extra))
            label = item.get("name")
            if not isinstance(label, str) or not label.isprintable() or not 1 <= len(label) <= 96:
                raise ValueError("Нужно короткое имя опыта")
            if label in labels or any(p.name == label for p in probes):
                raise ValueError("Повтор имени опыта")
            if ("pair" in item) == ("at" in item):
                raise ValueError("Укажите одно из полей at или pair")
            if "pair" in item:
                pair = item["pair"]
                if (
                    not isinstance(pair, list)
                    or len(pair) != 2
                    or not all(isinstance(k, str) and k in levels for k in pair)
                ):
                    raise ValueError("Неизвестная пара точек")
                a, b = (levels[k] for k in pair)
                at = {key: str(_number(a[key]) - _number(b[key])) for key in a}
            else:
                at = _table(item["at"])
            if set(at) != set(map(str, xs + ps)):
                raise ValueError(f"{label} требует значения всех переменных и параметров")
            point = {q: _number(at[str(q)]) for q in xs + ps}
            for guard in guards:
                value = sp.cancel(guard.xreplace(point))
                if value.is_finite is not True or value.is_zero is not False:
                    raise ValueError(f"{label} вне общей области определения")
            if item.get("output") not in outputs:
                raise ValueError(f"Неизвестный выход в опыте {label}")
            i = outputs.index(item["output"])

            def evaluate(e, point=point, label=label):
                v = sp.cancel(e.xreplace(point))
                if not isinstance(v, sp.Rational):
                    raise Unresolved(f"{label} требует рационального отклика каждого слагаемого")
                return v

            row = tuple(evaluate(term[i]) for term in terms)
            offset = evaluate(baseline[i])
            if group == "probe":
                tol = _number(item.get("tolerance", "0"))
                if tol < 0:
                    raise ValueError("Погрешность не может быть отрицательной")
                probes.append(Probe(label, row, offset, tol))
            else:
                if ("interval" in item) == ("value" in item):
                    raise ValueError("Укажите одно из полей value или interval")
                pair = item.get("interval", [item.get("value")] * 2)
                if not isinstance(pair, list) or len(pair) != 2:
                    raise ValueError("Нужны две границы интервала")
                lo, hi = map(_number, pair)
                bands.append(Band(row, lo - offset, hi - offset))
                labels.append(label)
    if len(bands) > 128 or len(probes) > 64:
        raise Unresolved("Поддерживается до 128 ограничений и 64 будущих измерений")
    return Library(
        state,
        outputs,
        tuple(names),
        baseline,
        tuple(terms),
        guards,
        tuple(bands),
        tuple(labels),
        tuple(probes),
        kernel,
        conserved,
    )
