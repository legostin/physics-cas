"""Study 028. Replay certificates and differentiate the original square roots."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import mpmath as mp
import sympy as sp

from physics_cas import continuation, exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from research.continuation_inputs import pion, source

ROOT = Path(__file__).resolve().parents[1]
CASES = ("recover", "pion", "physical")
LEMMAS = tuple(
    "Continuation." + k
    for k in ("euler", "weighted", "joinSlope", "unique", "monomial", "plus", "cubic", "quartic")
)


def check(v):
    if not v:
        raise ValueError("Не прошла независимая проверка 028")


def experiment(name):
    text = (ROOT / f"examples/continuation/{name}.toml").read_text()
    if name == "pion":
        check(text == source())
    return tomllib.loads(text)


def value(q):
    q = Q(q)
    return mp.mpf(q.numerator) / q.denominator


@mp.workdps(75)
def direct(model, length, example):
    # Independent numerical check of the witnesses. Calculate z and
    # differentiate in the original variable, without polynomial recurrence.
    spec = pion()
    rows = spec["readings"]
    cut = 4 * value("0.169") ** 2
    b = (cut * (cut + 4)) ** mp.mpf("0.25")
    scale = value(model["law"]["scale"])
    end = value(length) * scale
    tol = mp.mpf("1e-50")
    weights = list(map(value, example["weights"]))
    check(abs(sum(weights) - 1) <= tol and min(weights) >= 0)
    powers = model["law"]["powers"]
    check(len(powers) <= 1)

    def z(x):
        r = mp.sqrt(cut + x)
        return (r - b) / (r + b)

    def profile(p, x):
        return sum(int(c) * z(x) ** i for i, c in enumerate(p))

    coeff = [
        sum(w * int(p[i]) / profile(p, 0) for w, p in zip(weights, spec["profiles"], strict=True))
        for i in range(3)
    ]

    def a(x):
        return mp.polyval(coeff[::-1], z(x))

    def f(y):
        x = y / scale
        return a(x) + (x * mp.diff(a, x) / powers[0] if powers else 0)

    for i in range(33):
        x = end * i / 32
        check(min(f(x), -mp.diff(f, x), mp.diff(f, x, 2)) >= -tol)
    nodes = sorted({Q(r[1]) for r in rows if r[1] != "slope" and value(r[1]) > end})
    tail = dict(zip(nodes, map(value, example["tail"]), strict=True))
    left, h, previous = end, f(end), mp.diff(f, end)
    for q, u in tail.items():
        slope = (u - h) / (value(q) - left)
        check(previous - tol <= slope <= tol and u >= 0)
        left, h, previous = value(q), u, slope
    factor = value(example["factor"])
    slope = -mp.diff(f, 0)
    for _, x, l, r, *center in rows:
        if x == "slope":
            low, high = [value(n) / (6 * value("0.1973269804") ** 2) for n in ("0.431", "0.447")]
            v = slope
        else:
            v = tail[Q(x)] if Q(x) in tail else f(value(x))
            low, high = value(l), value(r)
            if center:
                c = value(center[0])
                low, high = c + factor * (low - c), c + factor * (high - c)
        check(low - tol <= v <= high + tol)
    return {"F(0.35)": mp.nstr(f(value("0.35")), 15), "-F'(0)": mp.nstr(slope, 15)}


def controls(reports):
    x = sp.Symbol("x")
    a = 3 / (sp.sqrt(1 + x) + 2)
    f = sp.diff(x * a, x)
    for _, q, l, r in reports["recover"]["input"]["continuation"]["readings"]:
        v = -f.diff(x).subs(x, 0) if q == "slope" else f.subs(x, sp.Rational(q))
        check(sp.Rational(l) < v < sp.Rational(r))
    check(
        [
            k
            for k, v in reports["recover"]["continuation"].items()
            if v["fit"]["status"] == "WITNESS"
        ]
        == ["T1"]
    )
    trials = {}
    for k, p in reports["pion"]["continuation"].items():
        w = p["fit"].get("sufficient")
        if w:
            trials[k] = direct(p, 2, w)
        if "extension" in p:
            e = p["extension"]
            trials[k + " extended"] = direct(p, e["through"], e["witness"]["sufficient"])
    phys = reports["physical"]
    check(
        phys["input"]["kernel"]["readings"]
        == [row[:4] for row in pion()["readings"] if row[1] != "slope"]
    )
    k = phys["kernel"]
    f = [Q(q, 1000) / (6 * Q("0.1973269804") ** 2) for q in (425, 429, 433)]
    ratios = [Q(1000, m) ** 2 / v for m, v in zip((1295, 1275, 1255), reversed(f), strict=True)]
    check(list(map(Q, k["ratio"])) == ratios)
    t = 2 * (ratios[1] - Q(1, 3))
    d = (1 - t) * 20 * x * (1 - x) ** 3 + t * 5 * x**4
    p = k["polynomial"]
    check(sp.expand(d - sum(Q(c) * x**i for i, c in enumerate(p["coefficients"]))) == 0)
    for i, m in enumerate(p["moments"]):
        check(sp.integrate(d * x**i, (x, 0, 1)) == Q(m))
    cert = p["previous"]
    for i in range(3):
        check(
            sp.integrate((x - Q(cert["bound"])) * x ** (i + 1), (x, 0, 1))
            == sum(Q(w) * Q(v) ** i for v, w in cert["nodes"])
        )
    comp = k["comparison"]
    check(comp["selected"] == "8/5" and Q(comp["monopole"]["8/5"]["gap"]) > Q(12, 1000))
    check([d["status"] for d in comp["omit_reading"]] == ["EXCLUDED"] * 6 + ["WITNESS"] * 2)
    return {"direct": trials, "mix": str(t), "cubic_quadrature": cert, "recover": "T1"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reports = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        src = run.certificate()
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        reports[name] = continuation.audit(path)
        if args.verify:
            verify(
                src + "".join(f"#print axioms {k}\n" for k in LEMMAS), theorem=THEOREM, also=LEMMAS
            )
        write_file(args.output / f"{name}.lean", src)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
