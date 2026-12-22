"""Lean checks of the compiled intervals, for all fixed-budget verdicts and the threshold."""

from fractions import Fraction as Q

from .relation_lean import RelationProof
from .scaling_laws import generate, read
from .synthesis_lean import _real

LEMMAS = tuple("Scaling." + k for k in ("rising", "corner", "realize", "clash", "common"))


def ordered_rows(problem, report):
    pool = {r.name: r for r in problem.pool}
    return [*problem.train, *(pool[t["opened"]] for t in report["tests"])]


def certificate(report):
    p = read(report["input"])
    laws = generate(p)
    rows = ordered_rows(p, report)
    proof = RelationProof()

    def rejected(factor, pairs):
        for key, (a, b) in pairs.items():
            law = laws[int(key)]
            l = law.limits(rows[a], factor)[0]
            h = law.limits(rows[b], factor)[1]
            claim = f"¬ ∃ c : ℝ, {_real(l)} ≤ c ∧ c ≤ {_real(h)}"
            if claim not in proof.checked:
                proof.claim(claim, "exact Scaling.clash (by norm_num)")
                proof.checked.add(claim)

    def admitted(factor, index, band):
        # Both endpoints of the intersection belong to all compiled intervals.
        l, h = map(Q, band)
        facts = [f"0 ≤ {_real(l)}", f"{_real(l)} ≤ {_real(h)}"]
        for r in rows:
            low, high = laws[index].limits(r, factor)
            facts.extend([f"{_real(low)} ≤ {_real(l)}", f"{_real(h)} ≤ {_real(high)}"])
        for i in range(0, len(facts), 10):
            goal = " ∧\n  ".join(facts[i : i + 10])
            if goal not in proof.checked:
                proof.claim(goal, "norm_num")
                proof.checked.add(goal)

    rejected(p.factor, report["all"]["rejected"])
    for key, band in report["all"]["ranges"].items():
        admitted(p.factor, int(key), band)
    end = report["threshold"]
    if "fails" in end:
        rejected(Q(end["fails"]), end["rejected"])
    admitted(Q(end["through"]), end["id"], end["range"])
    return (
        "-- Endpoint arithmetic for the compiled intervals. Law enumeration,\n"
        "-- corner construction, planning and external sample coverage are external.\n"
        "import PhysicsCAS.Scaling\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {lemma}\n" for lemma in LEMMAS)
    )
