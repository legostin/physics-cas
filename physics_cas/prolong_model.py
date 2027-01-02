"""Compile polynomial observables, variable dependence and commuting derivatives."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb

import sympy as sp

from .copy_algebra import check
from .expressions import Expressions, symbols
from .jets import Jets


def clean_names(table):
    check(type(table) is dict and table, "Нужна непустая таблица")
    result = symbols(list(table))
    check(all("_" not in k for k in table), "Знак _ зарезервирован для производных")
    return result


def axes_of(table, axes):
    out = []
    for val in table.values():
        check(type(val) is list and all(type(x) is str for x in val))
        check(set(val) <= set(axes) and len(set(val)) == len(val))
        out.append(frozenset(axes.index(x) for x in val))
    return out


def bounded_expand(expr):
    """Bound the work before distributing powers or substituted products."""

    def count(t):
        if t.is_Add:
            n = sum(count(a) for a in t.args)
        elif t.is_Mul:
            n = 1
            for a in t.args:
                n *= count(a)
        elif t.is_Pow:
            f, r = t.args
            check(r.is_Integer and 0 <= r <= 256, "Слишком высокая степень")
            n = comb(count(f) + int(r) - 1, int(r))
        else:
            n = 1
        check(n <= 10000, "Слишком много слагаемых для раскрытия скобок")
        return n

    count(expr)
    return sp.expand(expr)


def polynomial(source, parser):
    val = parser.parse(source)
    check(not parser.nonzero, "Нужен многочлен без деления на переменные")
    return bounded_expand(val)


def sparse(expr, names):
    return {m: Q(int(v.p), int(v.q)) for m, v in sp.Poly(expr, *names, domain=sp.QQ).terms() if v}


@dataclass
class System:
    jets: Jets
    inputs: list
    outputs: list
    forms: list
    labels: list
    tests: list
    zero: list
    guards: list
    variables: tuple
    coords: dict
    degree: int
    order: int
    product: sp.Expr


def compile_system(data):
    keys = {"axes", "fields", "outputs", "depends", "order"}
    check(
        type(data) is dict and keys <= data.keys() <= keys | {"tests", "guards", "degree"},
        "Проверьте axes, fields, outputs, depends, order",
    )
    axes = data["axes"]
    ax = symbols(axes)
    clean_names(data["fields"])
    clean_names(data["outputs"])
    data = data | {k: dict(sorted(data[k].items())) for k in ("fields", "outputs")}
    fields = symbols(list(data["fields"]))
    output = symbols(list(data["outputs"]))
    check(len({*ax, *fields, *output}) == len(ax) + len(fields) + len(output))
    check(type(data["depends"]) is dict and data["depends"].keys() == data["outputs"].keys())
    order = data["order"]
    check(type(order) is int and 1 <= order <= 3, "Допустимы порядки от 1 до 3")
    jets = Jets(ax, fields)
    inputs = axes_of(data["fields"], axes)
    deps = axes_of({k: data["depends"][k] for k in data["outputs"]}, axes)
    output_names = list(data["outputs"])
    parser = Expressions(fields)
    forms = [polynomial(src, parser) for src in data["outputs"].values()]
    tests = data.get("tests", {n: n for n in output_names})
    clean_names(tests)
    tests = dict(sorted(tests.items()))
    view = Expressions(output)
    sub = dict(zip(output, forms, strict=True))
    probes = [sp.Integer(1)] + [
        bounded_expand(polynomial(s, view).xreplace(sub)) for s in tests.values()
    ]
    cuts = {}
    coords = {}
    allowed = []
    for k in range(order + 1):
        for i, f in enumerate(fields):
            for key in combinations_with_replacement(range(len(axes)), k):
                v = sp.Symbol("_".join((str(f), *(axes[j] for j in key))))
                coords[v] = i, key
                if set(key) <= inputs[i]:
                    allowed.append(v)
                else:
                    cuts[v] = sp.S.Zero

    def derive(expr, key):
        for j in key:
            expr = bounded_expand(jets.D(expr, j).xreplace(cuts))
        return expr

    zero = []
    for level in range(1, order + 1):
        for i, expr in enumerate(forms):
            for key in combinations_with_replacement(range(len(ax)), level):
                if set(key) <= deps[i]:
                    continue
                val = derive(expr, key)
                if val != 0:
                    zero.append((i, key, val))

    guards = []
    guard_list = data.get("guards", [])
    check(
        type(guard_list) is list
        and len(guard_list) <= 16
        and all(type(v) is str for v in guard_list)
    )
    for name in guard_list:
        op, *dims = name.split("_")
        check(op in output_names and len(dims) <= order and all(j in axes for j in dims))
        i = output_names.index(op)
        key = tuple(sorted(axes.index(j) for j in dims))
        value = derive(forms[i], key)
        check(value != 0 and set(key) <= deps[i], "Условие ненулевой величины невозможно")
        guards.append((i, key, value))
    guard = sp.prod((t for _, _, t in guards), start=sp.S.One)
    used = set().union(
        *(x.free_symbols for x in probes),
        *(x.free_symbols for _, _, x in zero + guards),
    )
    names = tuple(v for v in allowed if v in used) or fields[:1]
    check(used <= set(names))
    base = sum(int(sp.Poly(t, *names).total_degree()) for _, _, t in guards)
    least = base + max(int(sp.Poly(f, *names).total_degree()) for f in probes)
    degree = data.get("degree", least)
    check(type(degree) is int and least <= degree, f"Для этих величин нужна степень ≥ {least}")
    return System(
        jets,
        inputs,
        deps,
        forms,
        ["1", *tests],
        probes,
        zero,
        guards,
        names,
        coords,
        degree,
        order,
        bounded_expand(guard),
    )
