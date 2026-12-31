"""Find and check a linear penalty for the two cubic tests of Study 114."""

from dataclasses import replace
from fractions import Fraction as Q

from . import ratio, ratio_check
from .ceiling import check
from .ratio_problem import parse


def penalty(c):
    check(type(c) is int and 2 <= c <= 1024)
    p = parse({"mode": "model", "bounds": [104, 104], "step": 1})
    return replace(
        p, floor=Q(0), prices=tuple(map(Q, (2 * c + 1, 4 * c - 4, 4 * c - 4))), start=Q(112 * c)
    )


def search():
    trace = []
    yes = no = None

    def attempt(c):
        nonlocal yes, no
        p = penalty(c)
        z = ratio.cut(p, p.start)
        trace.append({"coefficient": c, "status": z["status"], "work": z["work"]})
        check(z["status"] in ("proved", "witness"))
        item = {"coefficient": c, "report": z}
        if z["status"] == "proved":
            yes = item
            return True
        no = item
        return False

    hi = 2
    while not attempt(hi):
        hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if attempt(mid):
            hi = mid
        else:
            lo = mid
    return {"accepted": yes, "rejected": no, "trace": trace}


def verify(data):
    for side, role in (("accepted", "lower"), ("rejected", "upper")):
        c = data[side]["coefficient"]
        p = penalty(c)
        z = data[side]["report"]
        check(Q(z["factor"]) == p.start)
        obj = {"lower": None, "upper": None, "status": "bound", role: z}
        ratio_check.verify(obj, p)
        if role == "upper":
            h, w, t, e = map(Q, z["at"])
            gap = h + 2 * w + 2 * t - 56 * e
            check(gap > 0 and 4 * t - h + 4 * w >= 2 * c * gap)
    check(data["accepted"]["coefficient"] == data["rejected"]["coefficient"] + 1)
