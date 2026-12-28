"""Arithmetic of the reflected wells, orbits and joint clock-force transfer."""

from fractions import Fraction as Q

from . import saddle, segment_lean, virial_lean
from .campaign_lean import Certificates
from .evolve_lean import claim, rat
from .levels_models import number
from .mixing_bounds import rows
from .mixing_cover import TAU_LO
from .mixing_wave import Wave
from .segment_family import difference

LEMMAS = tuple(dict.fromkeys((*segment_lean.LEMMAS, *virial_lean.LEMMAS))) + tuple(
    "SaddleLaw." + s
    for s in (
        "sine",
        "cosine",
        "signals",
        "mode",
        "stationary",
        "path",
        "localPath",
        "constant",
        "absolute",
        "product",
        "rotate",
        "solution",
        "exactEnergy",
        "split",
        "opposite",
        "close",
        "conflict",
        "periodic",
        "clockError",
    )
)


def branch(proof, z, t):
    potential = z["common"]["potential"]
    E, F = map(rat, potential["budget"])
    low, high = map(rat, t["height"])
    i, j = t["shift"]
    claim(proof, [f"0 ≤ {low}", f"{low} ≤ {high}", f"{rat(t['orientation'])}=(-1:ℚ)^({i}+{j})"])
    if t["inertia"] != "open":
        (a, b), (p, q), (c, d) = t["matrix"]
        if t["inertia"] == "saddle":
            # Sign of the determinant at both possible cross-term endpoints
            # and at zero when that is in the interval.
            squares = [Q(p) ** 2, Q(q) ** 2]
            if Q(p) <= 0 <= Q(q):
                squares.append(Q(0))
            claim(
                proof, [f"{rat(x)}*{rat(y)} < {rat(min(squares))}" for x in (a, b) for y in (c, d)]
            )
        else:
            claim(
                proof,
                [
                    f"{rat(max(Q(p) ** 2, Q(q) ** 2))} < {rat(x)}*{rat(y)}"
                    for x in (a, b)
                    for y in (c, d)
                ],
            )
    if t["status"] == "center_above":
        claim(proof, [f"{F} < {low}"])
        return
    g = t["guard"]
    inp = z["input"]["source"] | {"padding": z["input"]["padding"]}
    segment_lean.line(proof, z["common"] | {"input": inp} | t, local=t["matrix"])
    a, b = map(Wave.load, z["common"]["endpoints"])
    endpoints = [w.energy(TAU_LO) for w in (a, b, difference(a, b))]
    segment_lean.extreme(
        proof,
        {
            "arc": [[v, v] for v in endpoints],
            "extrema_at": [t["minimum_at"]],
            "interval": [t["base_minimum"]],
        },
        1,
    )
    e = g["energy"]
    lower, upper = rat(t["energy_lower"]), rat(t["energy_upper"])
    checks = [f"{high}+{rat(e['range'][1])} ≤ {upper}"]
    if Q(t["energy_lower"]) > 0:
        checks.append(
            f"{lower} ≤ {low}+{rat(t['base_minimum'])}-{rat(e['mismatch'])}-{rat(e['quartic'])}"
        )
    if t["within"]:
        checks.append(f"{upper} ≤ {E}")
    if t["status"] == "over_budget":
        checks.append(f"{F} < {lower}")
    if t["connected"]:
        b = potential["matrix"][1]
        b = rat(max(abs(Q(u)) for u in b))
        a, c = rat(potential["matrix"][0][1]), rat(potential["matrix"][2][1])
        x, y = map(rat, t["start"])
        checks.extend(
            [
                f"{rat(t['center_path'])} ≤ {rat(t['path_upper'])}",
                f"{high}+{a}*{x}^2+2*{b}*{x}*{y}+{c}*{y}^2 ≤ {rat(t['path_upper'])}",
                f"{rat(t['path_upper'])} ≤ {E}",
            ]
        )
    claim(proof, checks)
    if t["status"] == "covered":
        x, y = map(rat, g["tube"])
        dx, dy = map(rat, g["axis_error"])
        claim(proof, [f"{x}*{dy}+{y}*{dx} ≤ {rat(g['motion_error'])}"])
        virial_lean.guard(
            proof,
            t["bounds"]
            | {
                "lower": potential,
                "upper": potential,
                "well": {"status": "assumed", "limits": g["tube"]},
                "corner": potential,
                "divisor": "1",
            },
            offset=t["height"][1],
        )


def match(proof, z):
    w = z["witness"]
    a, b = [z["trials"][k] for k in w["charts"]]
    lo, hi = map(rat, w["level"])
    claim(proof, [f"{lo} ≤ {hi}", f"{rat(w['signs'][0])} = -{rat(w['signs'][1])}"])
    if not w["same_clock"]:
        claim(
            proof,
            [
                f"{rat(a['guard']['motion_error'])}+{rat(b['guard']['motion_error'])} ≤ {rat(w['difference'])}"
            ],
        )
    for v in (a, b):
        for end in v["clock"]["ends"]:
            u, q = map(rat, end["level"])
            claim(proof, [f"{u} ≤ {lo}", f"{hi} ≤ {q}"])
        claim(
            proof,
            [
                f"{rat(v['bounds'][key])} ≤ {rat(w['bounds'][key])}"
                for key in ("curvature", "loss", "variation", "product", "clock")
            ],
        )
    end = z["charges"][0]
    D, s, d = map(rat, (end["D"], end["s"], end["delta"]))
    sign = rat(z["direction"])
    claim(proof, [f"0 < {d}", f"0 < {s}"])
    for h0 in z["input"]["charges"]:
        q, a, v, h = (rat(number(x)) for x in h0)
        claim(proof, [f"{sign}*({q}*{D}-{a}) ≤ {s}", f"{d} ≤ {sign}*({v}*{D}-{h})"])
    row = w["plan"]["strongest"][0]
    table = rows(z["input"]["data"])
    for key, sig in zip(w["charts"], w["signs"], strict=True):
        data = z | {
            "guard": w["bounds"],
            "direction": z["direction"] * z["trials"][key]["orientation"],
        }
        part = row | {"sign": sig}
        if "opening" in z:
            part["ceiling"] = z["opening"][key]["ceiling"]
        virial_lean.triple(proof, data, table, part)


def certificate(report):
    z = saddle.audit(report)
    proof = Certificates()
    proof.blocks.append("set_option maxRecDepth 10000")
    for t in z["trials"].values():
        branch(proof, z, t)
    if "witness" in z:
        match(proof, z)
    return (
        "-- Checks numerical inequalities for the chart, family and pair.\n"
        "-- The spectral expansion, orbit compilation and data reductions are external.\n"
        "import PhysicsCAS.Saddle\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
