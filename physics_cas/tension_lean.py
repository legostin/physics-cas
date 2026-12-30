"""Rational enclosure checks and a uniform separation after volume subtraction."""

from fractions import Fraction as Q
from itertools import product

from . import tension
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat
from .tension_rank import weight

LEMMAS = tuple(
    "Tension." + t
    for t in (
        "fraction",
        "ratios",
        "difference",
        "scale",
        "pair",
        "bounded",
        "edge",
        "corners",
        "row",
        "independent",
        "same",
        "aligned",
        "seventh",
        "tune",
    )
)


def interval(r):
    return f"(⟨{rat(r[0])},{rat(r[1])}⟩ : Tension.Interval)"


def enclosure(p, value, x, a, n, tail, full):
    lattice, analytic = map(rat, (value["lattice"], value["analytic"]))
    series = value["series"]
    facts(
        p,
        [
            f"{lattice} = {rat(tail)}*{a}*40^{n}",
            f"{analytic} = {rat(full)}*{a}*40^{n}*(10*{x})^{2 * len(series)}",
        ],
    )
    lo, hi = map(rat, value["value"])
    low, high = map(rat, series[0])
    for k, (l, h) in enumerate(series[1:], 1):
        low += f" + min 0 {rat(l)}*({x}/4)^{2 * k}"
        high += f" + max 0 {rat(h)}*({x}/4)^{2 * k}"
    facts(p, [f"{lo} ≤ {low} - {lattice} - {analytic}", f"{high} + {lattice} + {analytic} ≤ {hi}"])


def check_mode(p, r, row):
    a = weight(row["wave"])
    x = rat(r["x_max"])
    n = row["degree"]
    enclosure(p, row["volume"], x, a, n, 0, 2)
    for obj, s in zip(row["shapes"], r["sectors"], strict=True):
        enclosure(p, obj, x, a, n, s["tail"], s["norm"])
    if row["ratio"] is None:
        return
    v = [rat(z) for z in row["volume"]["value"]]
    facts(p, [f"0 < {v[0]}*{v[1]}", *(f"{a} ≤ {rat(row['cost'])}*|{t}|" for t in v)])
    for obj, (l, h) in zip(row["shapes"], row["ratio"], strict=True):
        facts(
            p,
            [
                f"{rat(l)} ≤ {rat(s)}/{t} ∧ {rat(s)}/{t} ≤ {rat(h)}"
                for s, t in product(obj["value"], v)
            ],
        )


def signed(r, s):
    return list(map(rat, r)) if s == 1 else [f"(-{rat(t)})" for t in reversed(r)]


def witness(p, r, w):
    by_wave = {tuple(v["wave"]): v for v in r["rows"]}
    x = rat(r["x_max"])
    args, scales = [], []
    for v in w["rows"]:
        rows = [by_wave[tuple(t)] for t in v["waves"]]
        for z in rows:
            check_mode(p, r, z)
        for i, pair in enumerate(v["delta"]):
            (a, b), (c, d) = [
                signed(row["ratio"][i], s) for row, s in zip(rows, v["signs"], strict=True)
            ]
            facts(p, [f"{rat(pair[0])} = {a}+{c}", f"{rat(pair[1])} = {b}+{d}"])
            args.append(interval(pair))
        if len(v["delta"]) == 1:
            args.append(args[-1])
        k = w["order"]
        h = rat(Q(v["cost"]) * (Q(r["x_max"]) / 4) ** (k - v["order"]))
        terms = [f"{rat(z['cost'])}*({x}/4)^{k - z['degree']}" for z in rows]
        facts(p, [f"{h} = " + " + ".join(terms)])
        scales.append(h)
    kind = "Independent" if len(scales) == 2 else "Aligned"
    stmt = " ".join(["Tension." + kind, *args, *scales, rat(w["lower"])])
    p.claim(stmt, f"apply Tension.{kind.lower()}\n  decide +kernel")


def certificate(report):
    r = tension.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 8000000\nset_option maxRecDepth 24000")
    x = rat(r["x_max"])
    j = r["input"]["cut"] + 1
    facts(p, [f"0 < {x}", f"{x} ≤ 1/40000"])
    for v in r["sectors"]:
        d = v["dimension"]
        k = (d + 1) // 2
        facts(
            p,
            [
                f"0 < {rat(v['norm'])}",
                f"1 ≤ 2*{j} - {(d + 5) // 2} + (1:ℚ)",
                f"2*({j}+1)^{k} ≤ 7*{j}^{k}",
                f"20*3^{d}*{j}^{k} ≤ {rat(v['tail'])}*32*3^4*7^{j}",
            ],
        )
    w = r["search"]["witness"]
    if w:
        witness(p, r, w)
    else:
        for row in r["rows"]:
            check_mode(p, r, row)
    return (
        "-- Conditional on the compiled Taylor coefficients, majorants and Fourier reduction.\n"
        "-- An open report verifies enclosures only. No claim of physical applicability.\n"
        "import PhysicsCAS.Tension\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
