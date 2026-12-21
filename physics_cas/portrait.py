"""An offline phase portrait for the quartic example, separate from the proof."""

import json
from html import escape
from pathlib import Path

import sympy as sp

from .model import Model, m, v, x


def portrait(model: Model, invariant: sp.Expr, source: str, axioms: list[str] | None):
    k, lam = sp.symbols("k lam")
    if model.force != -k * x - lam * x**3 or not model.values:
        raise ValueError("Для портрета нужна модель Даффинга с k, lam и таблицей [values].")
    # Interpret a result only after discovery. A numeric rescaling changes
    # neither the phase curves nor the physical energy shown in joules.
    energy = m * v**2 / 2 + k * x**2 / 2 + lam * x**4 / 4
    ratio = sp.cancel(invariant / energy)
    if not ratio.is_Rational or ratio == 0:
        raise ValueError("Найденный интеграл не соответствует фазовому портрету.")
    for key, lo, hi in (("m", 0.1, 5), ("k", -3, 3), ("lam", -3, 3)):
        n = model.values[key]
        if not lo <= n <= hi or round(n, 1) != n:
            raise ValueError(f"Портрет поддерживает {lo} ≤ {key} ≤ {hi} с шагом 0.1.")
    status = "Символьный результат · Lean не запускался"
    if axioms is not None:
        status = "Сохранение инварианта проверено в Lean"
    template = Path(__file__).with_name("portrait.html").read_text(encoding="utf-8")
    return (
        template.replace("@@VALUES@@", json.dumps(model.values, allow_nan=False))
        .replace("@@RATIO@@", escape(str(ratio)))
        .replace("@@STATUS@@", status)
        .replace("@@AXIOMS@@", escape(", ".join(axioms or []) or "нет отчёта"))
        .replace("@@LEAN@@", escape(source))
    )
