"""Formal numerical cuts for shape bounds and the selected shared law."""

from fractions import Fraction as Q
from itertools import pairwise

from .relation_lean import RelationProof
from .synthesis_lean import _real
from .universal_fit import axes, scale_range, section
from .universal_search import parse, unpack
from .universal_shape import matrix

LEMMAS = tuple(
    "Universal." + n for n in ("transform", "linearCut", "segment", "cycle", "ordered", "distinct")
)


def certificate(report):
    p, laws, systems = parse(report["input"])
    proof = RelationProof()
    claims = {}

    def add(statement):
        claims[statement] = None

    for mode in report["input"].get("shapes", []):
        shape = report["shapes"][mode]
        bounds, w = matrix(systems, p.factor, mode)
        for ids in shape["cycles"]:
            ratios = [w[i][j] for i, j in zip(ids, ids[1:] + ids[:1], strict=True)]
            add(" * ".join(map(_real, ratios)) + " < 1")
        for key in sorted(shape["gains"], key=int):
            v = shape["gains"][key]
            l, h = bounds[int(key)]
            add(f"{_real(l)} ≤ {_real(v)} ∧ {_real(v)} ≤ {_real(h)}")

    chosen = report["selection"]["shared"]["winner"]
    if chosen is not None:
        detail = report["details"][str(chosen)]["shared"]
        point = _real(detail["point"])
        hits = set(detail["passed_train"] + detail["passed_test"])
        pivots = sorted(
            (Q(detail["intervals"][name][0]), Q(end)) for name, end in detail["partition"].items()
        )
        for (_, x), (y, _) in pairwise(pivots):
            add(f"{_real(x)} < {_real(y)}")
        guards = [v for _, v in pivots]
        for system in systems:
            key = system.name
            if key not in detail["intervals"]:
                continue
            band = detail["intervals"][key]
            a, b = map(Q, band)
            w = _real(next(c for c in guards if a <= c <= b))
            add(f"{_real(a)} ≤ {w} ∧ {w} ≤ {_real(b)}")
            if key in hits:
                add(f"{_real(a)} ≤ {point} ∧ {point} ≤ {_real(b)}")
            elif Q(detail["point"]) < a:
                add(f"{point} < {_real(a)}")
            else:
                add(f"{_real(b)} < {point}")
    else:
        # No law works even for the first training system.
        i = next(i for i, s in enumerate(systems) if s.part == "train")
        system = systems[i]
        for law, entry in zip(laws, report["laws"], strict=True):
            lo, hi, _ = section(
                *axes(law, system, p.factor),
                *scale_range(law, system.scale),
                unpack(entry["cuts"])[i],
            )
            add(f"{_real(hi)} < {_real(lo)}")
    items = list(claims)
    for i in range(0, len(items), 8):
        proof.claim(" ∧\n  ".join(items[i : i + 8]), "norm_num")
    header = (
        "-- Cycle products, gains and membership for compiled intervals.\n"
        "-- Projection, graph construction and combinatorial proof checking are external.\n"
        "import PhysicsCAS.Universal\n"
    )
    body = proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
    return header + body + "".join(f"#print axioms {n}\n" for n in LEMMAS)
