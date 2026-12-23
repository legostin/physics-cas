"""Local inverse problem for a static spherical metric sourced by aligned two-forms."""

import sympy as sp

from .causality_symbol import check, strings
from .expressions import Expressions

r = sp.Symbol("r")


def profile(raw):
    check(isinstance(raw, dict) and set(raw) == {"lapse"})
    lang = Expressions((r,))
    lapse = sp.cancel(lang.parse(raw["lapse"]))
    check(lapse != 0)
    flux = sp.factor(r**4 * lapse.diff(r, 2) - 2 * r**2 * (lapse - 1))
    slope = sp.factor(r * flux.diff(r) / 2)
    # Keep holes even when rational simplification cancelled a denominator.
    guards = [sp.cancel(x).as_numer_denom()[0] for x in lang.nonzero]
    stiffness = sp.factor(flux - slope)
    poly = sp.Poly(1, r, domain=sp.QQ)
    for expr in [lapse, flux or sp.S.One, slope or sp.S.One, stiffness or sp.S.One, *guards]:
        for value in expr.as_numer_denom():
            factor = sp.Poly(value, r, domain=sp.QQ)
            check(not factor.is_zero and factor.degree() <= 120, "Проверьте степень и знаменатели")
            poly = poly.lcm(factor.sqf_part().monic())
    return lapse, flux, slope, poly


def analyze(raw):
    lapse, flux, slope, poly = profile(raw)
    # Pure magnetic branch I=1/(2r^4). Its density L(I(r)) is fixed by 2 G^r_r.
    density = sp.factor(2 * (r * lapse.diff(r) + lapse - 1) / r**2)
    check(sp.cancel(r**5 * density.diff(r) / 2 - flux) == 0)
    X = sp.Symbol("X", positive=True)
    magnetic = sp.factor(density.subs(r, (2 * X) ** (-sp.Rational(1, 4)))) if flux != 0 else None
    eps = sp.Rational(1, 10**7)
    while True:
        roots = [(a, b) for (a, b), _ in poly.intervals(inf=0, eps=eps) if b > 0]
        left = [sp.S.Zero] + [b for _, b in roots]
        right = [a for a, _ in roots] + [left[-1] + 2]
        if all(a < b for a, b in zip(left, right, strict=True)):
            break
        eps /= 2
    cells = []
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        p = (a + b) / 2
        value = lapse.subs(r, p)
        diff = slope.subs(r, p)
        check(value != 0 and (diff != 0 or slope == 0))
        verdict = (
            "nonstatic"
            if value < 0
            else "excluded"
            if diff < 0
            else "rigid"
            if diff == 0
            else "passes"
        )
        cells.append(
            {
                "cell": i,
                "sample": str(p),
                "lapse": str(value),
                "slope": str(diff),
                "status": verdict,
            }
        )
        if value > 0:
            S = flux.subs(r, p)
            if diff <= 0 and S > 0:
                cells[-1]["angular_squared_at_least"] = str(1 - diff / S)
            if flux == 0:
                source = "vacuum"
            elif S <= 0 or S <= diff:
                source = "energy_excluded"
            elif diff < 0:
                source = "metric_excluded"
            else:
                source = "magnetic"
            cells[-1]["source"] = source
            cells[-1]["flux"] = str(S)
            if S > 0:
                cells[-1]["magnetic_speed_squared"] = str(1 - diff / S)
    return {
        "flux": str(flux),
        "density_on_path": str(density),
        "magnetic_density": str(magnetic) if magnetic is not None else None,
        "magnetic_stiffness": str(sp.factor(flux - slope)),
        "bound_for_positive_flux_and_nonpositive_slope": str(sp.factor(1 - slope / flux))
        if flux != 0
        else None,
        "slope": str(slope),
        "cuts": str(sp.factor(poly.as_expr())),
        "positive_roots": [strings(pair) for pair in roots],
        "open_cells": cells,
    }
