"""Bounds for unmeasured material pairs without reconstructing any hidden fields."""

from dataclasses import replace
from fractions import Fraction as Q

import sympy as sp

from .coherence_rank import pivots
from .levels_models import number
from .reciprocity_fit import T, analyze, controls
from .reciprocity_rows import check, parse


def determinant(rows):
    # Entries are affine in a common scalar. Use the same calibration
    # throughout each determinant, including the replaced row.
    a = sp.Matrix([[u + T * v for u, v in zip(*r.contrast, strict=True)] for r in rows])
    return a.det(method="domain-ge")


def predict(p, spec):
    full = parse({k: v for k, v in spec.items() if k != "opened"})
    opened = {z.name for z in p.probes}
    available = {}
    for z in p.probes:
        available.setdefault(z.name.split("__")[0], []).append(z)
    n = len(p.fields)
    bases = {}
    for src, rows in available.items():
        pivot = pivots(sp.Matrix([z.contrast[0] for z in rows]).T)
        if len(pivot) != n:
            continue
        basis = [rows[i] for i in pivot]
        divisor = controls(determinant(basis), Q(-1), Q(1), n)
        if min(divisor) <= 0 <= max(divisor):
            continue
        bases[src] = basis, divisor
    result = {}
    for z in full.probes:
        src = z.name.split("__")[0]
        if z.name in opened or src not in bases:
            continue
        basis, divisor = bases[src]
        nums = [
            controls(determinant(basis[:i] + [z] + basis[i + 1 :]), Q(-1), Q(1), n)
            for i in range(n)
        ]
        lo, hi = [], []
        for j, d in enumerate(divisor):
            weights = [c[j] / d for c in nums]
            mid = sum(w * a.value for w, a in zip(weights, basis, strict=True))
            err = sum(abs(w) * a.width for w, a in zip(weights, basis, strict=True))
            lo.append(mid - err)
            hi.append(mid + err)
        result[z.name] = [str(min(lo)), str(max(hi))]
    return {
        "basis": {k: [v.name for v in b] for k, (b, _) in bases.items()},
        "bands": result,
        "count": len(result),
    }


def independently(parent, key, band):
    """Test an inconsistent holdout directly against an arbitrary linear
    response at the very same source. No matching parameters are reused.
    """
    src = key.split("__")[0]
    spec = parent["input"]
    entered = {k: spec["opened"][k] for k in parent["predictions"]["basis"][src]}
    p = parse({k: v for k, v in spec.items() if k != "later"} | {"opened": entered | {key: band}})
    silent = (Q(0),) * len(p.fields)
    probes = tuple(
        replace(
            z,
            columns=tuple((a, b, Q(0)) for a, b in zip(*z.contrast, strict=True)),
            contrast=(silent, silent),
        )
        for z in p.probes
    )
    return replace(p, probes=probes, indices=tuple((i,) for i in range(len(silent)))), (
        silent,
        silent,
    )


def validate(parent, later):
    check("predictions" in parent and "validation" not in parent)
    predictions = parent["predictions"]["bands"]
    check(isinstance(later, dict) and later and later.keys() <= predictions.keys())
    failed = {}
    for k, band in sorted(later.items()):
        check(isinstance(band, list) and len(band) == 2)
        mid, err = map(number, band)
        check(err > 0)
        a, b = map(Q, predictions[k])
        gap = max(a - mid - err, mid - err - b)
        if gap > 0:
            failed[k] = str(gap)
    status = "refuted" if failed else "overlap"
    witness = {}
    if failed:
        key = max(failed, key=lambda k: Q(failed[k]))
        witness[key] = analyze(*independently(parent, key, later[key]))
    return parent | {
        "input": parent["input"] | {"later": later},
        "status": status,
        "validation": {"failed": failed, "tested": len(later), "status": status, "check": witness},
    }
