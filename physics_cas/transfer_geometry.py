"""Lean arithmetic for the vector-mode conversion after material projection."""

from dataclasses import dataclass

import sympy as sp

from .layered_lean import Box, Calculation, exact
from .synthesis_lean import _real
from .validated import Unresolved


@dataclass(frozen=True)
class Term:
    code: str
    box: Box


def value(x):
    return Term(_real(x), exact(x))


def geometry(apparatus, charge, rate, gap):
    """Return an explicit formula, a verified lower endpoint and proof steps."""
    train, test = apparatus
    if sum(len(a.sphere) + len(a.plate) + len(a.reference) for a in apparatus) > 24:
        raise Unresolved()
    calc = Calculation()
    cache = {}

    def decay(x):
        if x == 0:
            return value(1)
        if x not in cache:
            if x <= 32:
                box = calc.exp(_real(-x), -x)
            else:
                endpoint = decay(sp.Integer(32)).box
                name = f"b{len(calc.lines)}"
                calc.lines.append(f"""have {name} : Box (Real.exp {_real(-x)}) 0 {_real(endpoint.hi)} :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) {endpoint.name}.2⟩""")
                box = Box(sp.S.Zero, endpoint.hi, name)
            cache[x] = Term(f"(Real.exp {_real(-x)})", box)
        return cache[x]

    def add(a, b):
        return Term(f"({a.code} + {b.code})", calc.add(a.box, b.box))

    def mul(a, b):
        return Term(f"({a.code} * {b.code})", calc.mul(a.box, b.box))

    def scale(a, x):
        return Term(f"({a.code} * {_real(x)})", calc.times(a.box, x))

    def absolute(a):
        b = a.box
        if b.lo >= 0:
            box = Box(b.lo, b.hi, f"(Box.absPos {b.name} (by norm_num))")
        elif b.hi <= 0:
            box = calc.step("absNeg", -b.hi, -b.lo, b.name, 3)
        else:
            raise Unresolved()
        return Term(f"|{a.code}|", box)

    def factor(layers, radius=None):
        out = value(0)
        depth = prev = sp.S.Zero
        for h, rho in layers:
            density = sum(x * y for x, y in zip(rho, charge, strict=True))
            term = decay(rate * depth)
            if radius is None:
                out = add(out, scale(term, density - prev))
            else:
                r = radius - depth
                phi = add(value(r - 1 / rate), scale(decay(2 * r * rate), r + 1 / rate))
                out = add(out, scale(mul(term, phi), (density - prev) / radius))
            depth += h
            prev = density
        if radius is None:
            out = add(out, scale(decay(rate * depth), -prev))
        return out

    def product(a):
        plate = factor(a.plate)
        if a.reference:
            plate = add(plate, scale(factor(a.reference), -1))
        return mul(absolute(plate), absolute(factor(a.sphere, a.radius)))

    num, den = product(test), product(train)
    ratio = Term(f"({num.code} / {den.code})", calc.div(num.box, den.box))
    calc.lines.append("""have piBox : Box Real.pi 3.141592 3.141593 :=
    ⟨Real.pi_gt_d6.le, Real.pi_lt_d6.le⟩""")
    pi = Term("Real.pi", Box(sp.Rational("3.141592"), sp.Rational("3.141593"), "piBox"))
    k = scale(mul(mul(ratio, pi), decay(gap * rate)), 2 * test.radius / (rate * 10**6))
    floor = sp.floor(k.box.lo * 10**5) / 10**5
    calc.lines.append(f"exact le_trans (by norm_num) {k.box.name}.1")
    return k.code, floor, "\n  ".join(calc.lines)
