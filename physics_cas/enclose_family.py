"""Cover the real hidden coefficient and construct rational witnesses separately."""

from dataclasses import dataclass
from fractions import Fraction as Q

import sympy as sp

from .drive_fit import old
from .drive_models import Action, action, check, integer
from .enclose_drive import sqrt_bounds


@dataclass(frozen=True, slots=True)
class Band:
    lo: Q
    hi: Q

    @classmethod
    def parse(cls, raw):
        return cls(*map(Q, raw))

    def show(self):
        return [str(self.lo), str(self.hi)]

    def contains(self, x):
        return self.lo <= x <= self.hi

    @property
    def mid(self):
        return (self.lo + self.hi) / 2

    def __neg__(self):
        return Band(-self.hi, -self.lo)

    def __add__(self, b):
        return Band(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return self + -b

    def __mul__(self, b):
        values = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Band(min(values), max(values))

    def scale(self, x):
        return self * Band(Q(x), Q(x))

    def square(self):
        return Band(
            0 if self.contains(0) else min(self.lo**2, self.hi**2), max(self.lo**2, self.hi**2)
        )

    def meet(self, b):
        lo, hi = max(self.lo, b.lo), min(self.hi, b.hi)
        if lo <= hi:
            return Band(lo, hi)

    def hull(self, b):
        return Band(min(self.lo, b.lo), max(self.hi, b.hi))


def family_bounds(reports):
    steps = [reports["hidden"]]
    if "refined" in reports:
        steps.append(reports["refined"])
    if any(s["status"] == "excluded" for s in steps):
        return "excluded", {}
    if steps[0]["status"] != "outer":
        return steps[0]["status"], {}
    bands = {}
    for step in steps:
        for key, raw in step.get("ranges", {}).items():
            z = Band.parse(raw)
            bands[key] = z if key not in bands else bands[key].meet(z)
            if bands[key] is None:
                return "excluded", {}
    if bands["R"].hi <= 0:
        return "excluded", {}
    lo, hi = bands["R"].lo, bands["R"].hi
    bands["lag"] = Band(
        Q(sqrt_bounds(sp.Rational(max(lo, 0)))[0]), Q(sqrt_bounds(sp.Rational(hi))[1])
    )
    for a, b in (("U", "P"), ("V", "T"), ("W", "H")):
        if not (bands[a] * bands["lag"]).meet(bands[b]):
            return "excluded", {}
    return "outer", bands


def lift(k, b):
    # A=-F1-kI and G=vv^T=2 rho I + k A - F2.
    u, v, w, lag = b["U"], b["V"], b["W"], b["lag"]
    x = lag.scale(2) - k.square() - k * u - b["B"]
    y = lag.scale(2) - k.square() - k * v - b["D"]
    z = -(k * w) - b["J"]
    if min(x.hi, y.hi) < 0:
        return None
    x = Band(max(x.lo, Q(0)), x.hi)
    y = Band(max(y.lo, Q(0)), y.hi)
    if not (x * y).meet(z.square()):
        return None
    return {
        "k": k,
        "lag": lag,
        "A11": -u - k,
        "A22": -v - k,
        "A12": -w,
        "G11": x,
        "G22": y,
        "G12": z,
    }


def partition(b, depth=11):
    # For |k| >= 1, G11 >= 0 implies |k| <= 2 lag + |U| + |B|.
    cutoff = 1 + int(2 * b["lag"].hi + sum(max(abs(b[n].lo), abs(b[n].hi)) for n in ("U", "B")))
    blocks = []
    counts = [0] * (depth + 1)

    def visit(lo, hi, j):
        current = lift(Band(lo, hi), b)
        if current is None:
            counts[j] += 1
            return
        if j < depth:
            mid = (lo + hi) / 2
            visit(lo, mid, j + 1)
            visit(mid, hi, j + 1)
        elif blocks and blocks[-1]["k"].hi == lo:
            prev = blocks[-1]
            blocks[-1] = {name: r.hull(prev[name]) for name, r in current.items()}
        else:
            blocks.append(current)

    visit(Q(-cutoff), Q(cutoff), 0)
    return {"cutoff": cutoff, "discarded": counts}, blocks


def root(x):
    a, b = sqrt_bounds(sp.Rational(x))
    return Q((a + b) / 2)


def nominal(b):
    # Choose seeds by factoring the central quartic. This step can fail
    # for a nonphysical center. It is never used to reject a family.
    u, v, w, d, e, j = [b[n].mid for n in ("U", "V", "W", "B", "D", "J")]
    r = root(max(Q(0), b["R"].mid))
    t = sp.Symbol("k")
    poly = sp.Poly((2 * r - d - t * (u + t)) * (2 * r - e - t * (v + t)) - (j + t * w) ** 2, t)
    for (l, h), _ in poly.intervals(eps=sp.Rational(1, 10**8)):
        k = Q(l + h) / 2
        x = 2 * r - d - k * (u + k)
        y = 2 * r - e - k * (v + k)
        z = -j - k * w
        if x + y <= 0:
            continue
        yield (-u - k, -v - k, -w, k, root(max(x, 0)), root(max(y, 0)) * (1 if z >= 0 else -1), r)


def candidates(b, limit, label, hidden):
    if hidden:
        seeds = list(nominal(b))
    else:
        seeds = [(-b["U"].mid, -b["V"].mid, -b["W"].mid, b["R"].mid)]
    seen = set()
    for q in range(1, limit + 1):
        for seed in seeds:
            values = tuple(Q(round(x * q), q) for x in seed)
            if values in seen:
                continue
            seen.add(values)
            a, c, d, *rest = values
            lag = rest[-1]
            if lag <= 0:
                continue
            if hidden:
                k, x, y, _ = rest
                tick = 2 * lag + k * a - x * x
                actual = [
                    -a - k,
                    -c - k,
                    -d,
                    tick,
                    2 * lag + k * c - y * y,
                    k * d - x * y,
                    -lag * (a + k),
                    -lag * (c + k),
                    -lag * d,
                    lag**2,
                ]
                if not all(b[n].contains(val) for n, val in zip("UVWBDJPTHR", actual, strict=True)):
                    continue
                K = sp.Matrix([[a, d, x], [d, c, y], [x, y, k]])
            else:
                if not all(
                    b[n].contains(val) for n, val in zip("UVWR", (-a, -c, -d, lag), strict=True)
                ):
                    continue
                K = sp.Matrix([[a, d], [d, c]])
            yield Action(label, sp.eye(K.rows), K, sp.eye(K.rows)[:2, :], lag)


def witness(campaign, b, block, limit, name, saved):
    if saved is not None:
        rec = saved["witness"]
        if rec is None:
            return None
        m = action(rec["model"], 2)
        check(any(m == candidate for candidate in candidates(b, limit, name, block is not None)))
        check(not block or block["k"].contains(Q(m.stiffness[2, 2])))
        fit = campaign.assess(m, old(rec, "fit"))
        check(fit is not None)
        return {"model": m.input(), "fit": fit}
    for m in candidates(b, limit, name, block is not None):
        if block and not block["k"].contains(Q(m.stiffness[2, 2])):
            continue
        fit = campaign.assess(m)
        if fit is not None:
            return {"model": m.input(), "fit": fit}
    return None


def classify(campaign, systems, limit, saved):
    integer(limit, 0, 256)
    vis = systems["visible"]
    visible = {"status": vis["status"]}
    if vis["status"] == "outer":
        bounds = {k: Band.parse(v) for k, v in vis["ranges"].items()}
        if bounds["R"].hi <= 0:
            visible["status"] = "excluded"
        else:
            visible["witness"] = witness(
                campaign, bounds, None, limit, "visible", old(saved, "visible")
            )
    state, b = family_bounds(systems)
    result = {"visible": visible, "hidden": state, "families": []}
    if state != "outer":
        return result
    proof, boxes = partition(b)
    result["partition"] = proof
    if not boxes:
        result["hidden"] = "excluded"
    for i, block in enumerate(boxes):
        name = f"family{i + 1}"
        fit = witness(campaign, b, block, limit, name, old(saved, "families", i))
        result["families"].append(
            {"name": name, "ranges": {k: v.show() for k, v in block.items()}, "witness": fit}
        )
    return result
