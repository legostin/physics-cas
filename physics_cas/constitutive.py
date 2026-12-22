"""Linearized electric and magnetic response in a fixed Cartesian frame."""

from itertools import permutations

import sympy as sp

from .optics_models import AXES, check


def diagonal(density, electric, magnetic, background):
    """Permittivities and inverse permeabilities at a homogeneous background.

    Conventions D = ∂L/∂E and H = −∂L/∂B. Refuse mixed or off-axis
    Hessians. Positivity and the range of an effective action are external.
    """
    fields = (*electric, *magnetic)
    check(len(electric) == len(magnetic) == 3 and len(set(fields)) == 6)
    check(
        set(background) == set(fields)
        and not set(fields)
        & set().union(*(sp.sympify(x).free_symbols for x in background.values()))
    )
    h = sp.hessian(density, fields).subs(background).applyfunc(sp.simplify)
    check(h.is_diagonal(), "Нужна диагональная квадратичная часть без смешивания E и B")
    eps = dict(zip(AXES, h.diagonal()[:3], strict=True))
    inv = dict(zip(AXES, [-v for v in h.diagonal()[3:]], strict=True))
    out = {"e" + i: eps[i] for i in AXES} | {"inv_m" + i: inv[i] for i in AXES}
    for i, j, k in permutations(AXES):
        check(inv[k] != 0)
        out["N" + i + j] = sp.sqrt(sp.cancel(eps[j] / inv[k]))
        out["Y" + i + j] = sp.sqrt(sp.expand(eps[j] * inv[k]))
    return out
