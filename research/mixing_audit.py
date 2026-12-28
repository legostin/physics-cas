"""Independent integer minors and a second, unreduced Taylor expansion for study 079."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, floor

from physics_cas.mixing_bounds import hardest, scenario
from physics_cas.mixing_cover import (
    TAU_HI,
    TAU_LO,
    Cut,
    check,
    leaves,
    refine,
    vector,
)
from physics_cas.tone_data import UNIT


@lru_cache(maxsize=16384)
def checked(turns):
    """Use |x| ≤ π here, with no quadrant reduction or conversion to binary floats."""
    c, s = vector(turns)
    x = TAU_LO * (turns - round(turns))
    cos, sin, v = Q(1), Q(0), Q(1)
    for j in range(1, 31):
        v *= x / j
        if j % 2:
            sin += (-1) ** (j // 2) * v
        else:
            cos += (-1) ** (j // 2) * v
    rem = Q(4**31, factorial(31)) + (TAU_HI - TAU_LO)
    check(abs(Q(c, UNIT) - cos) + rem <= Q(1, UNIT))
    check(abs(Q(s, UNIT) - sin) + rem <= Q(1, UNIT))
    return c, s


def det(a, b, c, d, e, f, g, h, i):
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def confirm(a, b, c, d, e, f, g, h, i, j):
    # Rows are (a,b,c,d), (b,e,f,g), (c,f,h,i), (d,g,i,j).
    k = det(a, b, c, b, e, f, c, f, h)
    z = (
        -d * det(b, e, f, c, f, h, d, g, i)
        + g * det(a, b, c, c, f, h, d, g, i)
        - i * det(a, b, c, b, e, f, d, g, i)
        + j * k
    )
    check(a > 0 and a * e > b * b and k > 0 and z > 0, "Неположительный главный минор")


def points(n):
    # Same tangent lines using the rational unit circle parametrization.
    tangents = []
    for j in range(n + 1):
        t = Q(2 * j, n) - 1
        tangents.append((2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)))
    for i in range(n):
        s, t = tangents[i]
        u, v = tangents[i + 1]
        det = s * v - t * u
        x, y = (v - t) / det, (s - u) / det
        check(y >= 0 and x * s + y * t == 1 and x * u + y * v == 1)
        yield x, y


@lru_cache(maxsize=16)
def integral(n):
    return [
        (x.numerator * y.denominator, y.numerator * x.denominator, x.denominator * y.denominator)
        for x, y in points(n)
    ]


def minors(cut, box, n, energy, *, sector=None):
    a, b, c, d = box
    du, dv = (b - a) ** 2, (d - c) ** 2
    z = 2 * cut.bound * TAU_LO**2 / energy
    norm = sum(map(abs, cut.weights))
    time = sum(abs(w) * (TAU_HI * t) ** 2 for w, t in zip(cut.weights, cut.times, strict=True))
    cross = 5 * Q(norm, UNIT) + time * (du + dv) / 8
    slack1 = 5 * Q(norm, UNIT) + du * (time + z) / 4 + cross * a / c
    slack2 = 5 * Q(norm, UNIT) + dv * (time + z) / 4 + cross * c / a
    for u, v in product((a, b), (c, d)):
        # Alternating fast and slow, and using the other sign of the mixed block.
        table = [(*checked(v * t % 1), *checked(u * t % 1)) for t in cut.times]
        vec = [(x, p, y, q) for x, y, p, q in table]

        def entry(i, j, vec=vec):
            return sum(w * row[i] * row[j] for w, row in zip(cut.weights, vec, strict=True))

        A, B, C, D, E, F, G, H, I, J = [entry(i, j) for i in range(4) for j in range(i, 4)]
        L = floor((z * u * u - slack1) * UNIT**2)
        R = floor((z * v * v - slack2) * UNIT**2)
        if sector is not None:
            check(L > 0 and R > 0)
        for x, y, h in integral(n) if sector is None else sector:
            confirm(
                R * h + x * A,
                y * B,
                x * C,
                y * D,
                L * h - x * E,
                y * F,
                -x * G,
                R * h + x * H,
                y * I,
                L * h - x * J,
            )


def check_cover(report):
    spec = report["input"]
    table, _, jump, _, models = scenario(spec)
    model = hardest(models)
    e, speed = Q(model["energy"]), Q(model["total_speed"])
    box = tuple(map(Q, model["box"]))
    proof = spec["certificate"]
    n = proof["sides"]
    cuts = [Cut.make(table, w, speed, jump, e) for w in proof["weights"]]
    refined = {}

    def bound(cut, ends):
        amounts = {}
        left = 0
        r = box[3] / box[0]
        for row, t, w in zip(table, cut.times, cut.weights, strict=True):
            check(row.side * w >= 0)
            if ends and w:
                check(abs(t - row.t) == row.width)
                loss = e * (r + 1 / r) * row.width**2 / 4
            else:
                check(t == row.t)
                loss = speed * row.width
            left += w * row.y - abs(w) * loss
            amounts[row.group] = amounts.get(row.group, 0) + w
        check(left - sum(map(abs, amounts.values())) * jump / 2 == cut.bound > 0)

    for item in cuts:
        bound(item, False)
    cells = leaves(box, proof["tree"], len(cuts))
    area = Q(0)
    tests = 0
    for cell, _, i in cells:
        a, b, c, d = cell
        area += (b - a) * (d - c)
        if cuts[i].covers(cell, n):
            todo = [cuts[i]]
        else:
            if i not in refined:
                refined[i] = refine(table, cuts[i], speed, jump, e, box, proof["refine"])
                check(len({sub.times for sub in refined[i]}) == len(refined[i]))
                for sub in refined[i]:
                    check(
                        all(
                            bool(a) == bool(b)
                            for a, b in zip(sub.weights, cuts[i].weights, strict=True)
                        )
                    )
                    bound(sub, True)
            todo = refined[i]
            check(len(todo) == 2 ** sum(w != 0 for w in cuts[i].weights))
        for cut in todo:
            check(
                sum(cut.weights) == 0
                and not sum(w * t for w, t in zip(cut.weights, cut.times, strict=True))
            )
            minors(cut, cell, n, e)
            tests += 4 * n
    check(tests == report["cover"]["matrices"] and area == (box[1] - box[0]) * (box[3] - box[2]))
    return {"area": str(area), "minors": 4 * tests, "matrices": tests}
