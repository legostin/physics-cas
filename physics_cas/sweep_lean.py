"""One inequality per quadrant, then a proof for every frequency in a closed interval."""

from fractions import Fraction as Q

from . import sweep
from .campaign_lean import Certificates
from .synthesis_lean import _real

LEMMAS = tuple(
    f"SweepLaw.{s}"
    for s in ("response", "sides", "combine", "cancel", "certified", "signs", "locked")
)


def block(cuts):
    terms = ["SweepLaw.Cut a b k " + " ".join(_real(int(z)) for z in row) for row in cuts]
    return "(" + " ∧\n      ".join(terms) + ")"


def phase(proof, cuts, lower):
    i = len(proof.claims)
    claim = f"∀ a b k : ℝ, {block(cuts)} →\n      {_real(lower)} ≤ k"
    steps = [
        "intro a b k d",
        "obtain ⟨r0,r1,r2,r3⟩ := d",
        "rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩",
    ]
    steps.extend(
        f"· exact SweepLaw.certified ha hb r{j} (by norm_num [SweepLaw.Valid])" for j in range(4)
    )
    proof.claim(claim, "\n  ".join(steps))
    return i


def complete(proof, leaves, lower):
    chunks = [phase(proof, e[2:], lower) for e in leaves]
    l, r = _real(Q(leaves[0][0])), _real(Q(leaves[-1][1]))
    parts = [
        f"({_real(Q(a))} ≤ f → f ≤ {_real(Q(b))} →\n      {block(rows)})" for a, b, *rows in leaves
    ]
    statement = f"∀ f a b k : ℝ, {l} ≤ f → f ≤ {r} →\n    "
    statement += " →\n    ".join([*parts, f"{_real(lower)} ≤ k"])
    lines = ["intro f a b k left right " + " ".join(f"r{j}" for j in range(len(parts)))]
    start = "left"
    for j, (i, entry) in enumerate(zip(chunks, leaves, strict=True)):
        last = j + 1 == len(leaves)
        end = "right" if last else f"h{j}"
        if not last:
            lines.append(f"by_cases {end} : f ≤ {_real(Q(entry[1]))}")
        lines.append(("" if last else "· ") + f"exact check{i} a b k (r{j} {start} {end})")
        if not last:
            start = f"l{j}"
            lines.append(f"have {start} := (lt_of_not_ge {end}).le")
    proof.claim(statement, "\n  ".join(lines))


def certificate(report):
    r = sweep.audit(report)
    proof = Certificates()
    for p in r.get("probes", {}).values():
        phase(proof, p["cuts"], Q(p["lower"]))
    if "band" in r:
        lower = Q(r["band"]["lower"])
        leaves = r["cells"] if "cells" in r else r["input"]["cells"]
        complete(proof, leaves, lower)
        if r["band"]["status"] == "refuted":
            proof.number(f"{_real(Q(r['input']['target']))} < {_real(lower)}")
    if "test" in r:
        a, b = map(Q, r["test"]["cost"])
        target = Q(r["scores"][r["picked"]])
        if a > target:
            proof.number(f"{_real(target)} < {_real(a)}")
        if b <= target:
            proof.number(f"{_real(b)} ≤ {_real(target)}")
    return (
        "-- Uniform lower bounds from aggregated contrasts. Clock preprocessing, prices,\n"
        "-- regressions and evaluations of held measurements are external.\n"
        "import PhysicsCAS.Sweep\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
