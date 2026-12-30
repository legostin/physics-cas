"""An orthonormal chart for the fixed-volume radius catalogue."""

from fractions import Fraction as Q

from .valley_lattice import check
from .valley_well import gram


def chart(blocks, scale):
    planes = []
    center = []
    offset = 0
    for b in blocks:
        group = b.group
        pairs = []
        n = group.order
        alpha, beta = b.shift
        for u, v, i, j, c in b.terms:
            if (u, v) == (0, 0):
                check(i == j == 0 and not b.b and b.a == 1)
                center.append({"start": offset, "count": n, "value": str(c * scale**b.weight)})
                continue
            check(not group.survives((i, j)) and not group.survives((2 * i, 2 * j)))
            for x, y in pairs:
                for t in (-1, 1):
                    check(not group.survives((i + t * x, j + t * y)))
            pairs.append((i, j))
            r = Q(n, 2) * scale ** (2 * b.weight) * (b.a - b.b * scale**2) * c**2
            check(r > 0)
            planes.append(
                {
                    "start": offset,
                    "count": n,
                    "wave": [u, v],
                    "radius_sq": str(r),
                    "turns": [
                        str((i * (x + alpha) + j * (y + beta) + (Q(1, 2) if c < 0 else 0)) % 1)
                        for x, y in group.nodes()
                    ],
                }
            )
        offset += n
    check(len(planes) == 4 and offset >= 9)
    waves = [z["wave"] for z in planes]
    radii = [Q(z["radius_sq"]) for z in planes]
    x = str(scale**2)
    check(gram(waves, radii) == [[x, "0"], ["0", x]])
    return {
        "center": center,
        "planes": planes,
        "radii": offset,
        "complement": offset - 1 - 2 * len(planes),
    }


def swaps(p):
    """Disjoint transpositions fixing the origin, one for each nontrivial inversion pair."""
    groups = {}
    for plane in p["planes"]:
        groups.setdefault(plane["start"], []).append(plane)
    out = []
    for offset, planes in groups.items():
        w = [z["wave"] for z in planes]
        check(
            (len(w) == 1 and any(w[0])) or (len(w) == 2 and w[0][0] * w[1][1] != w[0][1] * w[1][0])
        )
        col = [tuple(map(Q, z["turns"])) for z in planes]
        pos = {v: i for i, v in enumerate(zip(*col, strict=True))}
        check(len(pos) == planes[0]["count"])
        for key, i in pos.items():
            other = tuple(-t % 1 for t in key)
            check(other in pos)
            j = pos[other]
            if i < j:
                axis = next(h for h, t in enumerate(key) if 2 * t % 1)
                out.append(
                    {"pair": [offset + i, offset + j], "plane": p["planes"].index(planes[axis])}
                )
    check(len(out) > 2)
    return {"pairs": out, "kernel_floor": len(out), "extra_floor": len(out) - 2}


def point_group(g):
    """Which signed permutations of two fields preserve the ten active phases?"""
    nodes = set(g.nodes())
    tests = []
    for flip in (0, 1):
        for a in (1, -1):
            for b in (1, -1):
                missing = next(
                    (
                        i
                        for i, (x, y) in enumerate(g.nodes())
                        if ((a * (y if flip else x)) % 1, (b * (x if flip else y)) % 1) not in nodes
                    ),
                    None,
                )
                tests.append({"exchange": flip, "signs": [a, b], "missing": missing})
                check((missing is None) == (not flip and a == b))
    return {"tests": tests, "order": 2 * g.order}


def actions(p, g):
    """The induced permutations of ambient log radii for translations and inversion."""
    groups = {}
    for plane in p["planes"]:
        groups.setdefault(plane["start"], []).append(plane)
    generators = []
    for x, y, s in [(*t, 1) for t in g.nodes()] + [(Q(0), Q(0), -1)]:
        action = []
        for start, planes in groups.items():
            positions = {
                v: i for i, v in enumerate(zip(*(map(Q, z["turns"]) for z in planes), strict=True))
            }
            check(len(positions) == planes[0]["count"])
            step = [z["wave"][0] * x + z["wave"][1] * y for z in planes]
            for key in positions:
                new = tuple((s * (a + b)) % 1 for a, b in zip(key, step, strict=True))
                check(new in positions)
                action.append(start + positions[new])
        check(sorted(action) == list(range(p["radii"])))
        generators.append(action)
    check(len(set(map(tuple, generators))) == g.order + 1)
    return {"translations": generators[:-1], "inversion": generators[-1]}
