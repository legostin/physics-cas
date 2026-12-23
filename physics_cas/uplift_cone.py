"""Search null Ricci combinations for torus lifts in the four-dimensional Einstein frame."""

from copy import deepcopy
from functools import lru_cache

import sympy as sp

from .geometry import Metric
from .uplift_system import check, number

x, q, lam = sp.symbols("x q lam")
d, S, L = sp.symbols("d S L")
E = sp.symbols("E1:4")
B = sp.symbols("B1:4")
W = sp.symbols("w1:4")
box = sp.Symbol("box")
gradient = sp.symbols("g0:4")


@lru_cache(maxsize=1)
def combine():
    """Ei,Bi are squared internal norms. The vertical weight is one."""
    time = S - L - box / 2 - gradient[0] - sum(E) / 2
    spatial = [
        L + s * S + box / 2 - gradient[i + 1] + (E[i] - (sum(B) - B[i])) / 2
        for i, s in enumerate((-1, 1, 1))
    ]
    internal = -box + (sum(B) - sum(E)) / 2
    total = internal + d * time + sum(w * (time + y) for w, y in zip(W, spatial, strict=True))
    (weights,) = sp.solve([total.diff(b) for b in B], W, dict=True)
    check(all(v > 0 for v in weights.values()))
    reduced = sp.expand(total.subs(weights))
    check(not reduced.has(*B))
    check(
        sp.expand(
            reduced
            - (
                (d + 2) * S
                - d * L
                - (d + 2) * (box + sum(E)) / 2
                - (d + sp.Rational(3, 2)) * gradient[0]
                - sum(gradient[1:]) / 2
            )
        )
        == 0
    )
    return {
        "weights": [str(weights[w]) for w in W],
        "vertical": "1",
        "combined": str(reduced),
        "necessary": str(sp.expand(reduced.subs(dict.fromkeys([box, *E, *gradient], 0)))),
    }


@lru_cache(maxsize=1)
def magnetic():
    """Compute a sharp circle witness from the 5D metric, in ingoing coordinates."""
    v, r, z, p, y, h = sp.symbols("v r z p y h")
    f = 1 - 2 / r + q / r**2 - lam * r**2
    base = sp.diag(-f, 0, r**2 / (1 - z**2), r**2 * (1 - z**2), 0)
    base[0, 1] = base[1, 0] = 1
    fibre = sp.Matrix([0, 0, 0, h * z, 1])
    metric = Metric((v, r, z, p, y), base + fibre * fibre.T)
    basis = sp.eye(5)
    basis[4, 3] = -h * z
    ric = (basis.T * metric.ricci * basis).applyfunc(sp.cancel)
    radial = ric[0, 1]
    angular = sp.cancel(ric[2, 2] / base[2, 2])
    vertical = ric[4, 4]
    check(
        ric
        == sp.diag(radial * base[:2, :2], angular * base[2:4, 2:4], vertical).applyfunc(sp.cancel)
    )
    along = sp.cancel(angular - radial)
    outside = sp.cancel(vertical - radial)
    (y2,) = sp.solve(along, h**2)
    bound = sp.cancel(outside.subs(h**2, y2))
    check(y2 == 4 * q and sp.cancel(bound - 3 * (q / r**4 - lam)) == 0)
    return {
        "angular_null": str(sp.factor(along)),
        "vertical_null": str(sp.factor(outside)),
        "saturating_h_squared": str(y2),
        "remaining": str(sp.expand(bound)),
        "ricci_components": 15,
    }


def exterior(charge, k):
    """A rational interior counterexample, or existence on the whole open exterior."""
    check(0 < charge < sp.Rational(9, 8) and k > 0)

    def speed(u):
        return sp.expand(u**2 - 2 * u**3 + charge * u**4 - k)

    # Exactly one negative zero. A positive discriminant forces three positive zeros.
    check(sp.discriminant(speed(x), x) > 0, "Нужны три простых положительных горизонта")
    out = {
        "q": str(charge),
        "lambda": str(k),
        "threshold": str(charge / 16),
        "constant_radius_action": "excluded",
    }
    if charge > 1 and 16 * k >= charge:
        out.update(
            status="circle_witness",
            boundary="equal" if 16 * k == charge else "strict",
            h_squared=str(4 * charge),
        )
    else:
        # Search rational points below 1/2 without rounding the cosmological root.
        lo, hi = sp.S.Zero, sp.S.Half
        for _ in range(2048):
            mid = (lo + hi) / 2
            if 1 - 3 * mid + 2 * charge * mid**2 < 0 or speed(mid) > 0:
                hi = mid
            else:
                lo = mid
            if speed(mid) > 0 and charge * mid**4 < k:
                out.update(
                    status="no_torus",
                    point=str(mid),
                    speed=str(speed(mid)),
                    circle_deficit=str(3 * (k - charge * mid**4)),
                )
                break
        else:
            raise ValueError("Не удалось отделить горизонты рациональной пробой")
    return out


def cone(spec):
    if "channels" in spec:
        from . import channels

        check(set(spec) == {"channels"})
        run = channels.study(spec["channels"])
        check("transport" in run and set(run["input"]) == {"parent"})
        cases = {}
        for patch in run["transport"]["patches"]:
            params = patch["point"]
            root = params["e"]
            check(root.startswith("sqrt(") and root.endswith(")"))
            key = (number(root[5:-1]), number(params["k"]))
            if key not in cases:
                cases[key] = patch["name"]
        patches = {v: exterior(*key) for key, v in cases.items()}
    else:
        check(
            set(spec) == {"exterior"}
            and isinstance(spec["exterior"], dict)
            and set(spec["exterior"]) == {"q", "lambda"}
        )
        patches = {
            "given": exterior(number(spec["exterior"]["q"]), number(spec["exterior"]["lambda"]))
        }
    return {"cone": deepcopy(combine()), "circle": dict(magnetic()), "patches": patches}
