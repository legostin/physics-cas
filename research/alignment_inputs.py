"""Study 078. All spectra here are synthetic. Material sensitivities follow 064 and 065."""

import tomllib
from fractions import Fraction as Q
from functools import lru_cache

from .calibrate_inputs import materials
from .orbit_inputs import sources
from .reciprocity_inputs import ROOT

FLOW = ROOT / "examples/workflow/alignment.toml"
DESIGN = {"frequencies": [1, 4], "resolution": "1/10"}
PAIR = "TA6V_PtRh"
SLOTS = 4
MATERIAL = {"pair": PAIR, "slots": SLOTS}
# Ratios (1-w) and w for hypercharge and weak gauge response.
W = Q("0.23")
P = (Q(1), Q(1))
R = (Q(2), Q(-1))
ROT = (Q(3, 5), Q(4, 5))


@lru_cache(maxsize=256)
def charges(src, plus, minus, t):
    bodies = materials()

    def mass(q):
        return 1 - sum(Q(q[k]) for k in ("q", "electron", "delta"))

    s = sources()[src]
    a, b = bodies[plus], bodies[minus]
    return (
        mass(s["charge"]) - t * Q(s["effect"]["nuclear"]),
        Q(s["charge"]["alpha"]),
        mass(a) - mass(b) - t * (a["term"] - b["term"]) / 10,
        a["alpha"] - b["alpha"],
    )


def forms(signs, axes=(), w=W, K=6, t=Q(0), src="Earth", plus="TA6V", minus="PtRh"):
    """Build the two physical quadratic forms directly in the geometric axes."""
    _, sl, sc = signs
    u, a, d, h = charges(src, plus, minus, t)
    e = -(1 - w + w * sl)
    z = -K * sc
    s = Q(u * z + a * e)
    delta = Q(d * z + h * e)
    x, y, v = s * delta, s * delta, delta
    for i, j, k in axes:
        ex, ey = -(1 - w) * i - w * j, -(1 - w) * i - w * sl * j
        qx, qy = -K * k, -K * sc * k
        b, c = u * qx + a * ex, u * qy + a * ey
        r, f = d * qx + h * ex, d * qy + h * ey
        x, y, v = x + b * r, y + c * f, v + (b * f + c * r) / 2
    return (Q(0), Q(0), e), (x, y, v)


def spectrum(laws, ratio=4, p=P, q=R, rotation=ROT, radius=0):
    """Convolve positive and negative Fourier coefficients in geometric axes."""
    i, j = rotation
    pos = {
        1: (i * p[0] / 2, i * p[1] / 2, j * p[0] / 2, j * p[1] / 2),
        ratio: (-j * q[0] / 2, -j * q[1] / 2, i * q[0] / 2, i * q[1] / 2),
    }
    coeff = pos | {-k: (a, -b, c, -d) for k, (a, b, c, d) in pos.items()}
    data = {}
    for name, (x, y, v) in zip(("X", "Y"), laws, strict=True):
        for line, k in zip("abc", (2, 2 * ratio, 1 + ratio), strict=True):
            re = im = Q(0)
            for m, (a, b, c, d) in coeff.items():
                if k - m in coeff:
                    e, f, g, h = coeff[k - m]
                    re += x * (a * e - b * f) + y * (c * g - d * h) + 2 * v * (a * g - b * h)
                    im += x * (a * f + b * e) + y * (c * h + d * g) + 2 * v * (a * h + b * g)
            data[name + line] = [str(4 * re), str(4 * im), str(radius)]
    return data


def inputs():
    # This calibration example has h=3, k=4, t=10, g=2 in the normal axes.
    # Its magnitudes are in artificial units.
    toy = spectrum(((3, -3, 4), (16, 4, 8)), rotation=(Q(1), Q(0)))

    def pick(r=0):
        return {k: [a, b, str(r)] for k, (a, b, _) in toy.items() if k != "Yc"}

    def reveal(a, b, r=0):
        return {"readings": {"Yc": [a, b, str(r)]}}

    noise = "1/10"
    resonant = spectrum(((3, -3, 4), (16, 4, 8)), ratio=3, rotation=(Q(1), Q(0)))
    genuine = (1, -1, 1)
    op = [(1, 1, 0)]
    neutral = [(1, 1, 0), (1, -1, 0)]
    hidden = [(-1, 1, 1)] * 2 + [(0, 1, 1)] * 5

    def physical(signs, axes, w=W, rotation=ROT, rad=0):
        return DESIGN | {"readings": spectrum(forms(signs, axes, w), rotation=rotation, radius=rad)}

    # A 45-degree rotation uses a common irrational scale, squared in both readings.
    equal = physical(genuine, op, rotation=(Q(1), Q(1)))
    equal["readings"] = {
        k: [str(Q(a) / 2), str(Q(b) / 2), t] for k, (a, b, t) in equal["readings"].items()
    }
    baseline = physical(genuine, [])
    readings = baseline["readings"].copy()
    outcome = readings.pop("Yc")
    return {
        "simple": {
            "latent": ["a", "b"],
            "outputs": {"width": "a+b", "gap": "a-b", "ratio": "4*a*b"},
            "degree": 2,
        },
        "blind": DESIGN | {"readings": pick()},
        "hit": reveal(48, 16),
        "change": reveal(51, 17),
        "phase": DESIGN | {"readings": toy | {"Ya": [-6, 32, 0], "Yc": [44, 28, 0]}},
        "sign": DESIGN | {"readings": toy | {"Xc": [-8, 24, 0], "Yc": [-16, 48, 0]}},
        "off": DESIGN
        | {"readings": toy | {"Xa": [0, 0, 0], "Ya": [0, 0, 0], "Xc": [0, 0, 0], "Yc": [0, 0, 0]}},
        "noise": DESIGN | {"readings": pick(noise)},
        "reject": reveal(51, 17, noise),
        "loose": DESIGN | {"readings": pick("1/2") | reveal(51, 17, "1/2")["readings"]},
        "merged": {"frequencies": [1, 3], "readings": resonant},
        "pretend": DESIGN | {"readings": resonant},
        "detuned": {"frequencies": [1, "3.01"], "resolution": "0.1", "readings": resonant},
        "fault": {"frequencies": [1, 3], "readings": resonant | reveal(51, 17)["readings"]},
        "geometry": DESIGN | MATERIAL,
        "earth": DESIGN,
        "direct": DESIGN | {"readings": readings},
        "returned": {"readings": {"Yc": outcome}},
        "one": physical(genuine, op),
        "masked": physical(genuine, neutral),
        "unmixed": physical(genuine, op, rotation=(Q(1), Q(0))),
        "maximal": equal,
        "fine": physical(genuine, op, rad="0.00000452"),
        "coarse": physical(genuine, op, rad="0.00000453"),
        "hidden": physical((1, 1, -1), hidden, Q(2, 9)),
        "visible": physical((1, 1, -1), hidden),
        "same": physical((1, 1, 1), op),
    }


def archived():
    return {k: tomllib.loads((ROOT / f"examples/alignment/{k}.toml").read_text()) for k in inputs()}
