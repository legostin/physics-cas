"""Coefficient bounds, representative signs and reduced source identities."""

from fractions import Fraction as Q

import sympy as sp

from .enclose_family import Band
from .rational_box import Ratio
from .relation_lean import RelationProof
from .synthesis_lean import _real
from .tube_models import SECTORS, Y, check, compile_rows, density, profile

LEMMAS = tuple(
    "Tube." + k
    for k in (
        "reconstruct",
        "geometry",
        "dual",
        "mixture",
        "branch",
        "source",
        "symmetric",
        "floor",
        "admissible",
        "paired",
    )
)


def projection(proof, rows, d, fit):
    def upper(item, goal):
        prices = [Q(0)] * len(rows)
        for j, p in item["dual"]:
            prices[j] = Q(p)
        proof.bound(rows, goal, Q(item["bound"]), prices)

    if "conflict" in fit:
        upper(fit["conflict"], (0,) * d)
        proof.claim(_real(fit["conflict"]["bound"]) + " < 0", "norm_num")
    if "point" in fit:
        proof.point(rows, list(map(Q, fit["point"])))
        for i, item in enumerate(fit["ends"]):
            sign = 1 if i % 2 else -1
            upper(item, tuple(sign * int(i // 2 == j) for j in range(d)))


def positive(proof, p, lo=Q(0), hi=Q(1), depth=6):
    controls = Ratio.compile(p, 1, (Y,)).controls((Band(lo, hi),))[0]
    if min(controls) <= 0:
        check(depth, "Для знака не найдено короткого сертификата Бернштейна")
        mid = (lo + hi) / 2
        positive(proof, p, lo, mid, depth - 1)
        positive(proof, p, mid, hi, depth - 1)
        return
    slack = min(controls) / 2
    power = list(reversed(sp.Poly(p - slack, Y).all_coeffs()))
    proof._section({"at": [lo, hi], "power": power, "controls": [x - slack for x in controls]})
    proof.claim(f"0 < {_real(slack)}", "norm_num")


def validation(proof, r, f):
    v = r["validation"]
    trial = r["plan"]["trials"][r["plan"]["selected"]]
    lo, hi = v["squared"]
    for name in SECTORS:
        if v["sectors"][name] == "excluded":
            x, z = trial["outer"][name]
            goal = (
                f"({_real(z)})^2 < {_real(lo)}"
                if Q(z) ** 2 < Q(lo)
                else f"{_real(hi)} < ({_real(x)})^2"
            )
            proof.claim(goal, "norm_num")
        if v["sectors"][name] == "witness":
            h = trial["point"][name][0]
            proof.claim(f"{_real(lo)} ≤ {_real(h)}^2 ∧ {_real(h)}^2 ≤ {_real(hi)}", "norm_num")
    m = v["mixture"]
    if m["status"] == "witness":
        a = Q(m["electric_fraction"])
        d = density(f)
        positive(proof, d**2 - 4 * a * (1 - a) * d.subs(Y, 0) ** 2)
        w, h = map(_real, (trial["point"]["electric"][0], m["H"]))
        proof.claim(
            f"(1-{_real(a)})/{h} + {_real(a)}*{h} = {w} ∧ "
            f"0 < (2*{_real(a)}-1)*(2*{_real(a)}*{h}-{w}) ∧ "
            f"{_real(lo)} ≤ {h}^2 ∧ {h}^2 ≤ {_real(hi)}",
            "norm_num",
        )


def certificate(r):
    proof = RelationProof()
    for name, fit in r["fits"].items():
        d = int(name)
        projection(proof, compile_rows(r["input"]["data"], d), d, fit)
    if r["status"] == "certified":
        point = r["fits"][str(r["input"]["degree"])]["point"]
        f = profile(list(map(Q, point)))
        for p in (f, -f.diff(Y, 2), density(f)):
            positive(proof, p)
        if "validation" in r:
            validation(proof, r, f)
    return (
        "-- Compiled projections, representative signs and endpoint comparisons.\n"
        "-- Tensor reduction, interval transport and data translation are external.\n"
        "import PhysicsCAS.Tube\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
