"""Outer LP for simultaneous source and calibration uncertainty, in a nonzero chart."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .coherence_fit import interior, project
from .contrast import dot
from .latent_lp import add_eq, negate, optimum, vector
from .latent_models import axis
from .orbit_fiber import branch
from .orbit_resolution import contrast
from .repair_fit import unpack


def combine(a, x, b, y):
    return tuple(a * i + b * j for i, j in zip(x, y, strict=True))


@dataclass(frozen=True)
class Strip:
    name: str
    f: tuple
    gain: tuple
    lo: Q
    hi: Q

    def factors(self, p):
        return dot(self.f, p), dot(self.gain, p)


def slabs(p, ref, data):
    """For W=(X,D), every y obeys D y = (f W)(gain W), including zero gains."""
    square = axis(len(p.table.channels) + 1, len(p.table.channels))
    cuts = []
    for name, (s, a, lo, hi) in data.items():
        h = contrast(p, ref, s)
        cuts.append(Strip(name, a + (Q(0),), negate(h) + (Q(1),), lo, hi))
    return square, cuts


def limit(rows, form, proof):
    """Only the dual bound is needed here. Round outwards before forming products."""
    ends = []
    certs = []
    scale = 10**30
    for sign in (-1, 1):
        direction = form if sign == 1 else negate(form)
        opt = optimum(rows, direction)
        if "ray" in opt:
            ends.append(None)
            certs.append(None)
            continue
        value = Q(opt["value"])
        upper = Q(-((-value * scale) // 1), scale)
        ends.append(sign * upper)
        certs.append({"value": str(value), "dual": opt["dual"]})
        if proof:
            prices = unpack(opt["dual"], len(rows))
            proof.unique(rows, direction, value, [prices.get(i, Q(0)) for i in range(len(rows))])
            proof.rounded(value, upper)
    return tuple(ends), certs


def tighten(rows, square, remote, proof, log):
    """Bound each response before using signal/response. Never divide across zero."""
    ranges = {}

    def box(form, name):
        if form not in ranges:
            ends, certs = limit(rows, form, proof)
            log.append(
                {
                    "form": name,
                    "ends": [str(v) if v is not None else None for v in ends],
                    "duals": certs,
                }
            )
            ranges[form] = ends
        return ranges[form]

    def live():
        margin, ok = interior(rows, {"D": square}, proof)
        log.append({"margin": margin})
        return ok

    if not live():
        return False
    for item in remote:
        box(item.f, item.name)
    for item in remote:
        a, b = ranges[item.f]
        if a == b == 0 and not item.lo <= 0 <= item.hi:
            rows.append((tuple(Q(0) for _ in square), Q(-1)))
        if a is None or b is None or a <= 0 <= b:
            continue
        corners = [y / x for y in (item.lo, item.hi) for x in (a, b)]
        lo, hi = min(corners), max(corners)
        rows.extend(
            [(combine(lo, square, -1, item.gain), Q(0)), (combine(1, item.gain, -hi, square), Q(0))]
        )
        if proof:
            proof.quotient(a, b, item, lo, hi)
    if not live():
        return False
    for item in remote:
        box(item.gain, item.name + ".gain")
    # The two lower and two upper affine bounds on f*g over its rectangle.
    for item in remote:
        for i, a in enumerate(ranges[item.f]):
            for j, b in enumerate(ranges[item.gain]):
                if a is None or b is None:
                    continue
                form = combine(b, item.f, a, item.gain)
                if i == j:
                    rows.append((combine(1, form, -item.hi, square), a * b))
                else:
                    rows.append((combine(item.lo, square, -1, form), -a * b))
    return live()


def outer(p, ref, data, signs, zero, goals, proof):
    square, strips = slabs(p, ref, data)
    rows = branch(p, [(negate(square), Q(0))], signs)
    if zero is not None:
        gain = negate(contrast(p, ref, zero)) + (Q(1),)
        add_eq(rows, gain, Q(0))
    remote = []
    for item in strips:
        if item.gain == square:
            rows.extend([(item.f, item.hi), (negate(item.f), -item.lo)])
        elif zero is None or data[item.name][0] != zero:
            remote.append(item)
    rec = {"reference": ref, "zero": zero, "signs": list(signs), "steps": []}
    if not tighten(rows, square, remote, proof, rec["steps"]):
        return rec, None
    optima = {k: project(rows, {"D": square}, v, proof) for k, v in goals.items()}
    rec["bounds"] = optima
    point = vector(rec["steps"][-1]["margin"], "point")[:-1]
    return rec, (strips, rows, point)
