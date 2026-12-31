"""Exact independent relative price radius for a unique optimal deletion set."""

from dataclasses import replace
from fractions import Fraction as Q

from . import rescale_fit as fit
from .casimir_shells import check


def selected(result):
    return {frozenset(f["omitted"]) for f in result["families"]}


def cap(rows, mask):
    # At this ratio every competitor saving even one selected term beats
    # the proposed optimum. Positive prices are integers.
    return Q(1 + sum(r.price for i, r in enumerate(rows) if i not in mask))


def reprice(rows, mask, ratio):
    return [
        replace(r, price=r.price * (ratio.numerator if i in mask else ratio.denominator))
        for i, r in enumerate(rows)
    ]


def special(result):
    if result["status"] == "impossible":
        return {"status": "inconsistent"}
    if result["cost"] == 0:
        return {"status": "exact"}
    if len(result["families"]) > 1:
        return {"status": "tie", "radius": "0"}
    return None


def measure(names, rows, readings, result):
    shortcut = special(result)
    if shortcut:
        return shortcut
    (mask,) = selected(result)
    ratio = cap(rows, mask)
    while True:
        altered = fit.search(names, reprice(rows, mask, ratio), readings)
        options = selected(altered)
        if mask in options:
            if options == {mask}:
                check(ratio == cap(rows, mask))
                return {"status": "forced", "check": altered}
            return {
                "status": "boundary",
                "radius": str((ratio - 1) / (ratio + 1)),
                "check": altered,
            }
        other = min(options, key=lambda c: tuple(sorted(c)))
        # The common part cancels, including all large shared penalties.
        a = sum(rows[i].price for i in other - mask)
        b = sum(rows[i].price for i in mask - other)
        check(b > 0 and 1 < Q(a, b) < ratio)
        ratio = Q(a, b)


def changed(rows, result, margin):
    (mask,) = selected(result)
    if margin["status"] == "forced":
        ratio = cap(rows, mask)
    else:
        z = margin["radius"]
        check(type(z) is str and 0 < len(z) <= 100)
        rho = Q(z)
        check(0 < rho < 1 and z == str(rho))
        ratio = (1 + rho) / (1 - rho)
    return reprice(rows, mask, ratio)


def verify(names, rows, readings, result, margin):
    shortcut = special(result)
    if shortcut:
        check(margin == shortcut)
        return
    check(type(margin) is dict and margin["status"] in ("forced", "boundary"))
    forced = margin["status"] == "forced"
    check(set(margin) == ({"status", "check"} if forced else {"status", "check", "radius"}))
    altered = margin["check"]
    fit.verify(names, changed(rows, result, margin), readings, altered)
    options = selected(altered)
    check(selected(result) <= options and (len(options) == 1) == forced)
