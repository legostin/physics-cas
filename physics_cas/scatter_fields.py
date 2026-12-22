"""Reduce a diagonal background to transverse field actions and compare reciprocal profiles."""

from fractions import Fraction as Q

import sympy as sp

from .bridge_models import num
from .drive_models import check, integer


def reductions():
    """g=diag(-a²,b²,c²,d²). A polarization supplies an inverse metric factor."""
    a, b, c, d = sp.symbols("a b c d", positive=True)
    volume = a * b * c * d
    v = a / b
    result = {}
    for field, factor in (("scalar", 1), ("Ay", 1 / c**2), ("Az", 1 / d**2)):
        kinetic = volume * factor / a**2
        stiffness = volume * factor / b**2
        weight = sp.simplify(kinetic * v)
        check(sp.simplify(weight * v - stiffness) == 0)
        result[field] = {
            "weight": str(weight),
            "kinetic": str(kinetic),
            "stiffness": str(stiffness),
        }
    return result


def duals(models):
    return {
        key: other
        for key, r in models.items()
        for other, t in models.items()
        if tuple(-v for v in r) == t
    }


def export(report, settings):
    """An individual region only. Speed is a choice, not inferred from the power data."""
    check(isinstance(settings, dict) and set(settings) == {"profile", "region", "speed", "channel"})
    name = settings["profile"]
    check(name in report.get("survivors", report["plan"]["active"]), "Профиль исключён")
    media = report["models"][name]["impedances"]
    j = integer(settings["region"], 0, len(media) - 1)
    v = num(settings["speed"])
    channel = settings["channel"]
    check(v > 0 and channel in ("direct", "dual"))
    weight = Q(media[j])
    if channel == "dual":
        weight = 1 / weight
    return {
        "axes": ["t", "x"],
        "fields": ["u"],
        "degree": 2,
        "translations": True,
        "lagrangian": f"(({weight / v})*u_t^2-({weight * v})*u_x^2)/2",
    }
