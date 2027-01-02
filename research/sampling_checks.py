"""Exhaustive small angular controls, budget certificates and a near-edge experiment."""

import argparse
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from physics_cas import lab, sampling, sampling_lean, workflow
from physics_cas.lean import verify
from physics_cas.sampling import check
from physics_cas.synthesis_lean import THEOREM

from .sampling_inputs import CASES, FLOW, load, recipe


def covers(n, d, k):
    """All subsets of n regular sites covered by d arcs k lattice steps long.

    Slide the left edge of each nonempty covering arc to its first covered
    site. Test every set of d distinct starting sites, allowing redundant
    arcs. Take the downward closure in the Boolean lattice.
    """
    arcs = [sum(1 << ((i + j) % n) for j in range(k + 1)) for i in range(n)]
    good = bytearray(1 << n)
    for choice in combinations(arcs, d):
        m = 0
        for bitset in choice:
            m |= bitset
        good[m] = 1
    for mask in range((1 << n) - 1, 0, -1):
        if good[mask]:
            for i in range(n):
                good[mask & ~(1 << i)] = 1
    return good


def controls():
    impossible = examined = extreme = coverage = 0
    for n in range(2, 12):
        for d in range(1, min(n, 5)):
            for k in range(n):
                verdict = sampling.study({"degree": d, "angle": str(Q(k, 2 * n))})
                sets = covers(n, d, k)
                examined += len(sets) - 1
                missed = [s.bit_count() for s in range(1, len(sets)) if not sets[s]]
                coverage += len(missed)
                if verdict["status"] == "impossible":
                    check(not missed)
                    impossible += 1
                else:
                    bound = verdict["homogeneous_minimum"]
                    check(not missed or min(missed) >= bound)
                    if n % bound == 0:
                        regular = sum(1 << (j * (n // bound)) for j in range(bound))
                        check(not sets[regular])
                        extreme += 1
    return {
        "site_counts": [2, 11],
        "degrees": [1, 4],
        "nonempty_subsets_tested": examined,
        "noncoverable": coverage,
        "fully_coverable_parameter_pairs": impossible,
        "minimal_regular_witnesses": extreme,
    }


def run(folder, lean=False):
    from .sampling_figure import figure

    check(FLOW.read_text() == recipe())
    flow = workflow.run(FLOW)
    results = flow["results"]
    check(results.keys() == CASES.keys())
    for name, (_, data, status) in CASES.items():
        row = sampling.audit(results[name])
        check(data == load(name) and row["status"] == status)
        proof = sampling_lean.certificate(row)
        if lean:
            print(name, verify(proof, theorem=THEOREM, also=sampling_lean.LEMMAS), flush=True)
        lab.write_file(folder / (name + ".lean"), proof)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(
        [(results[t]["lower"], results[t]["upper"]) for t in ("quartic", "near", "closer", "large")]
        == [(15, 15), (137, 147), (533, 543), (105705, 105715)]
    )
    lab.write_file(folder / "sampling.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(controls()))
    lab.write_file(folder / "budget.svg", figure(results))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
