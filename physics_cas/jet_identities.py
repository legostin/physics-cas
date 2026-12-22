"""Check identities in arbitrary functions of one variable after differentiation."""

import sympy as sp
from sympy.core.function import AppliedUndef

from . import curved_lean
from .expressions import symbols
from .locus import Locus


def compile_rows(rows, coordinate, orders):
    """Replace a finite list of jets with independent real variables.

    Equalities proved for every jet remain true on the jets of smooth
    functions. Terms outside the declared jet algebra must not disappear.
    """
    repl = {}
    for field, degree in orders.items():
        if (
            not isinstance(field, AppliedUndef)
            or field.args != (coordinate,)
            or not 0 <= degree <= 12
        ):
            raise ValueError("Нужна функция одной координаты и порядок от 0 до 12")
        names = symbols([f"{field.func}{i}" for i in range(degree + 1)])
        for j, name in enumerate(names):
            repl[field.diff(coordinate, j)] = name
    names = set(repl.values())
    if len(names) != len(repl):
        raise ValueError("Повтор имён производных")

    def convert(term):
        term = sp.sympify(term)
        if names & term.free_symbols:
            raise ValueError("Имя производной занято параметром")
        value = term.xreplace(repl)
        if not value.is_rational_function() or value.has(sp.Derivative, sp.Function, sp.Float):
            raise ValueError("Осталась необъявленная функция или производная")
        return value

    compiled = ((key, tuple(map(convert, terms))) for key, terms in rows)
    return tuple(curved_lean.clear(compiled, Locus({}, (), (), 0, 0), (coordinate,)))
