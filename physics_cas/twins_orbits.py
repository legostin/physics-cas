"""Search a translation catalogue for matching values, gradients and Hessians."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from sympy import factorint

from .casimir_profiles import powers
from .casimir_shells import check
from .radiative_orbits import candidates


@lru_cache(maxsize=64)
def radical(a):
    table = factorint(a.numerator * a.denominator)
    r = prod(int(k) for k, v in table.items() if v % 2)
    c = Q(prod(int(k) ** (v // 2) for k, v in table.items()), a.denominator)
    check(r * c * c == a)
    return r, c


@lru_cache(maxsize=256)
def signature(blocks):
    """All first derivatives vanish by inversion. Compare the same extra dimension."""
    n = sum(b.group.order for b in blocks)
    check(all(b.weight == 1 and b.b == Q(5, 4) * b.a for b in blocks))
    out = []
    for k in range(1, n + 1):
        sums = defaultdict(Q)
        for b in blocks:
            r, c = radical(b.a) if k % 2 else (1, Q(1))
            for i, x in enumerate(powers(b, n)[k - 1]):
                sums[i, r] += x * c * b.a ** (k // 2)
        out.append(tuple(sorted((i, r, t) for (i, r), t in sums.items() if t)))
    return tuple(out)


def rings(blocks):
    """Recover two perpendicular pentagons, including their signs, by phase matching."""
    if len(blocks) != 1:
        return None
    b = blocks[0]
    if b.a != Q(1, 5) or b.terms != ((2, 0, 1, 0, Q(1, 2)), (0, 2, 0, 1, Q(1, 2))):
        return None
    i, j = b.shift
    for parity in (1, -1):
        pos = {((u + i) % 1, parity * (v + j) % 1): k for k, (u, v) in enumerate(b.group.nodes())}
        for cosine in (1, -1):
            h = Q(1 - cosine, 4)
            for sine in (1, -1):
                ix = []
                for a, c in ((h, h), (Q(1 - sine, 4), Q(1 + sine, 4))):
                    ix.append([pos.get(((a - Q(k, 5)) % 1, (c + Q(k, 5)) % 1)) for k in range(5)])
                if None in ix[0] or None in ix[1]:
                    continue
                check(sorted(ix[0] + ix[1]) == list(range(10)))
                return {"cosine": cosine, "sine": sine, "axis": int(parity < 0), "order": ix}
    return None


def match(g, cap, winding):
    check(g.order == 10)
    groups = defaultdict(list)
    samples = []
    for row, blocks in candidates(g, cap, winding, None):
        check(len(samples) < 256)
        s = signature(tuple(blocks[1:]))
        groups[s].append(len(samples))
        samples.append({"id": row["id"], "dimension": len(s) + 10, "rings": rings(blocks[1:])})
    signatures = list(groups)
    mismatch = defaultdict(int)
    for i, a in enumerate(signatures):
        for b in signatures[:i]:
            degree = (
                0
                if len(a) != len(b)
                else next(j for j, (u, v) in enumerate(zip(a, b, strict=True), 1) if u != v)
            )
            mismatch[str(degree)] += len(groups[a]) * len(groups[b])
    twins = []
    for ids in groups.values():
        for idx, i in enumerate(ids):
            for j in ids[:idx]:
                left, right = sorted(
                    [i, j], key=lambda t: (samples[t]["rings"] or {"sine": 0})["sine"]
                )
                a, b = [samples[t]["rings"] for t in (left, right)]
                ok = bool(
                    a
                    and b
                    and a["sine"] == -b["sine"]
                    and a["cosine"] == b["cosine"]
                    and a["axis"] == b["axis"]
                )
                twins.append({"pair": [left, right], "degree": 6 if ok else None})
    count = len(samples)
    check(sum(mismatch.values()) + len(twins) == count * (count - 1) // 2)
    return {
        "samples": samples,
        "classes": len(groups),
        "mismatch": dict(sorted(mismatch.items())),
        "twins": twins,
    }
