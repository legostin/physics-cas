"""Solve time-of-return constraints for unimodular two-dimensional transfers."""

import json
from copy import deepcopy
from fractions import Fraction as Q

import sympy as sp

from . import lab
from .rosen import number

FORMAT = "physics-cas/pulses/1"
X = sp.Symbol("t")


def check(ok, message="Недопустимые параметры повторения импульсов"):
    if not ok:
        raise ValueError(message)


def sign(e):
    check(type(e) is int and e in (-1, 1), "Допустимы знаки −1 и 1")
    return e


def parse(s):
    check(type(s) is dict and s.get("mode") in ("waves", "spectrum", "plan"))
    mode = s["mode"]
    if mode == "waves":
        check(set(s) == {"mode"})
        return [], range(1, 3), -1, 8
    digits = number(s.get("digits", 8), 1, 24)
    req = s.get("conditions", [])
    check(type(req) is list and len(req) <= 8)
    jobs = []
    for pair in req:
        check(type(pair) is list and len(pair) == 2)
        jobs.append([number(pair[0], 1, 24), sign(pair[1])])
    keys = {"mode", "conditions", "digits"}
    if mode == "spectrum":
        check(jobs and set(s) <= keys)
        return jobs, (), None, digits
    check(set(s) <= keys | {"first", "last", "target"})
    start = number(s.get("first", 1), 1, 24)
    last = number(s.get("last", max(start, 12)), start, 24)
    return jobs, range(start, last + 1), sign(s.get("target")), digits


def poly(q):
    return sp.Poly(q, X, domain=sp.QQ)


def row(p):
    return [str(q) for q in reversed(p.all_coeffs())]


def powers(top):
    """M^n = u_n(t) M + v_n(t) I. Start with n=0."""
    u, v = poly(0), poly(1)
    out = [(u, v)]
    t = poly(X)
    for _ in range(top):
        u, v = t * u + v, -u
        out.append((u, v))
    return out


def common(polys):
    """GCD with certificates in both directions over Q[t]."""
    g = polys[0]
    check(g.LC() == 1)
    weights = [poly(1)]
    for f in polys[1:]:
        if f.is_zero or g.is_one or f.rem(g).is_zero:
            weights.append(poly(0))
            continue
        a, b, g = g.gcdex(f)
        weights = [a * e for e in weights]
        weights.append(b)
    return g, weights, [p.exquo(g) for p in polys]


def spectrum(jobs, digits):
    table = powers(max(n for n, _ in jobs))
    equations = []
    for n, e in jobs:
        u, v = table[n]
        equations.extend((u, v - e))
    g, weights, factors = common(equations)
    eps = sp.Rational(1, 10 ** max(digits, 4))
    while True:
        roots = g.intervals(eps=eps)
        check(len(roots) == g.degree() and all(m == 1 for _, m in roots))
        brackets = [(Q(l), Q(u)) for (l, u), _ in roots]
        end = Q(-2)
        separated = True
        for l, r in brackets:
            if l <= end or r >= 2:
                separated = False
            end = r
        if separated:
            break
        eps /= 10
    return {
        "conditions": deepcopy(jobs),
        "equations": [row(p) for p in equations],
        "common": row(g),
        "combination": [row(w) for w in weights],
        "factors": [row(f) for f in factors],
        "traces": [[str(l), str(r)] for l, r in brackets],
    }


def study(s):
    base, counts, target, digits = parse(s)
    records = []
    for m in counts:
        records.append(spectrum([*base, [m, target]], digits))
        if records[-1]["traces"]:
            break
    if not counts:
        records.append(spectrum(base, digits))
    ok = bool(records[-1]["traces"])
    result = {
        "format": FORMAT,
        "input": deepcopy(s),
        "trace_domain": ["-2", "2"],
        "status": "possible" if ok else "excluded",
        "search": records,
        "count": len(records[-1]["traces"]),
    }
    if counts:
        result["first"] = records[-1]["conditions"][-1][0] if ok else None
    if s["mode"] == "waves":
        check(result["first"] == 2 and records[-1]["traces"] == [["0", "0"]])
        result["wave"] = {
            "cells": 4,
            "scale_range": "(pi^2/16,48] for plateau",
            "mixing_range": "[-1,1]",
            "transverse": "-I",
            "delta_v": "2*m",
            "normalization": "du/dlambda=1, norm=-m",
            "internal": "R^Y_uYu / R^X_uXu = r at u=1/2",
            "closed_error_Ruu_for_extremes": "pi^2/16 for plateau",
            "scope": "Smooth plane waves, crossing neutral geodesics, flat exterior.",
        }
    return result


def audit(result):
    from .pulses_check import verify

    check(type(result) is dict and result.get("format") == FORMAT)
    try:
        check(lab.encode(result) == lab.encode(study(result["input"])), "Отчёт изменён")
        verify(result)
    except (LookupError, TypeError, ArithmeticError, AttributeError) as exc:
        raise ValueError("Некорректный отчёт об импульсах") from exc
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(r)["input"] | extra)


def summary(r):
    if "first" in r:
        print("Первое подходящее число повторений", r["first"] or "в заданном диапазоне нет")
    print("Допустимых значений следа в (−2, 2)", r["count"])
    for a, b in r["search"][-1]["traces"]:
        print(a if a == b else f"({a}, {b})")
    if "wave" in r:
        print("Четыре гладких импульса, совпадает весь перенос нейтральных проб")
        print("Внутреннее отношение приливных компонент при u = 1/2 равно r")


def main(argv):
    from . import pulses_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "pulses",
        "Найти одинаковое действие серий импульсов",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=pulses_lean,
    )
