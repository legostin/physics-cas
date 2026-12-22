"""Study 029. Recompute, audit, and independently count overlap in decimal arithmetic."""

import argparse
import tomllib
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

from physics_cas import lab, scaling
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.scaling_audit import audit, check, maximum
from physics_cas.scaling_laws import generate, read
from physics_cas.scaling_lean import LEMMAS, certificate
from physics_cas.scaling_search import study, threshold
from physics_cas.synthesis_lean import THEOREM
from research.scaling_inputs import DATA, ROOT

CASES = ("orbits", "fields", "galaxies")
RAW = DATA / "sparc_bounds.txt"


def spec(name):
    return tomllib.loads((ROOT / "examples/scaling" / f"{name}.toml").read_text())


def decimal(q):
    v = Q(q)
    return D(v.numerator) / D(v.denominator)


def recount(report):
    raw = [tuple(map(int, line.split())) for line in report["sample_text"].splitlines()]
    sample = report["sample"]
    check(len(raw) == sample["count"] == 2693)

    @lru_cache(None)
    def exp(v):
        return D(10) ** (D(v) / 100)

    def value(v):
        if isinstance(v, str):
            return decimal(v)
        a, b = v["ticks"]
        return exp(a) - (exp(b) if b is not None else 0)

    with localcontext() as ctx:
        ctx.prec = 72
        for i, law in enumerate(report["laws"]):
            k, n = law["k"], law["n"]
            (a,) = law["powers"]

            def at(x, y, k=k, n=n, a=a):
                first = exp(k * y - a * x)
                return first - exp((k - n) * y + (n - a) * x) if n else first

            bands = [
                (max(0, at(r if a >= 0 else l, u)), at(l if a >= 0 else r, v)) for l, r, u, v in raw
            ]
            for group in ("support", "joint"):
                if str(i) not in sample[group]:
                    continue
                if group == "joint":
                    left, right = map(decimal, report["all"]["ranges"][str(i)])
                    bands = [(max(l, left), min(h, right)) for l, h in bands]
                bottom, top, c = sample[group][str(i)]
                check(maximum(bands) == bottom == top)
                if c is not None:
                    v = value(c)
                    check(sum(l <= v <= h for l, h in bands) == top)


def controls(r):
    check(r["orbits"]["laws"][79]["powers"] == [3, -1])
    check(r["orbits"]["all"]["ranges"] == {"79": ["4", "4"]})
    check(r["fields"]["all"]["ranges"] == {"27": ["1", "1"]})
    data = r["galaxies"]
    recount(data)
    check(data["sample"]["possible_best"] == ["150"])
    check(data["sample"]["support"]["150"][:2] == [2077, 2077])
    check(len(data["all"]["core"]) == 5)
    p = read(data["input"])
    rows = p.train + p.pool
    laws = generate(p)
    half = [
        law for law, item in zip(laws, data["laws"], strict=True) if item["slopes"] == ["1/2", "1"]
    ]
    checked = threshold(half, rows, p.bits)
    slope = {
        "count": len(half),
        "law": half[checked["id"]].describe(p.variables),
        "fails": checked["fails"],
        "through": checked["through"],
    }
    models = {}
    for name, changes in [
        ("wider", {"factor": "11/10"}),
        ("larger", {"power": 8, "order": 6, "transition": 8}),
        ("omit_b01", {"pool": data["input"]["pool"][1:]}),
    ]:
        trial = audit(study(data["input"] | changes))
        b = trial["threshold"]
        out = trial["all"]
        plan = trial["next"]
        models[name] = {
            "programs": len(trial["laws"]),
            "survive": len(out["ranges"]),
            "slopes": sorted({tuple(trial["laws"][int(i)]["slopes"]) for i in out["ranges"]}),
            "through": b["through"],
            "fails": b["fails"],
            "leader": trial["laws"][b["id"]],
            "next": None if plan is None else {k: v["worst"] for k, v in plan["options"].items()},
        }
    return {"flat": slope, "variants": models, "decimal_recount": len(laws)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    out = args.output
    reports = {}
    for name in CASES:
        report = audit(study(spec(name), RAW.read_text() if name == "galaxies" else None))
        reports[name] = report
        proof = certificate(report)
        if args.verify:
            verify(proof, theorem=THEOREM, also=LEMMAS)
        write_file(out / f"{name}.lean", proof)
        write_file(out / f"{name}.json", encode(report))
        print(name, flush=True)
    response = scaling.export(reports["galaxies"], 150, "gbar")
    run = lab.experiment(tomllib.loads(response))
    check(run.report["search"]["functional_rank"] == 1)
    proof = run.certificate()
    if args.verify:
        verify(proof)
    write_file(out / "response.toml", response)
    write_file(out / "response.json", encode(run.report))
    write_file(out / "response.lean", proof)
    write_file(out / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
