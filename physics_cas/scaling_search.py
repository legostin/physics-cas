"""Exact exclusion, smallest sufficient data sets, and adaptive tests."""

from fractions import Fraction as Q
from itertools import combinations

from .scaling_laws import common, consensus, generate, read, require

FORMAT = "physics-cas/scaling/1"


def vector(values):
    return list(map(str, values))


def core(rows, conflicts):
    """A law is refuted when the sample contains both ends of some bad pair.
    Accumulate a bitset of refuted laws, including one-row contradictions.
    """
    if not conflicts:
        return []
    if len(rows) > 16:
        return None
    n = len(rows)
    pair = [[0] * n for _ in range(n)]
    for index, bands in enumerate(conflicts):
        for i, (l, h) in enumerate(bands):
            for j in range(i + 1):
                a, b = bands[j]
                if max(l, a) > min(h, b):
                    pair[i][j] |= 1 << index
    target = (1 << len(conflicts)) - 1
    cache = {(): 0}
    for size in range(1, n + 1):
        for group in combinations(range(n), size):
            last = group[-1]
            mask = cache[group[:-1]]
            for j in group:
                mask |= pair[last][j]
            if mask == target:
                return [rows[j].name for j in group]
            cache[group] = mask
    raise ArithmeticError("Не удалось подтвердить исключения")


def fit(laws, rows, factor):
    kept = {}
    rejected = {}
    conflicts = []
    support = {}
    restores = {r.name: [] for r in rows} if 1 < len(rows) <= 16 else None
    for i, law in enumerate(laws):
        bands = [law.limits(r, factor) for r in rows]
        l, h, p, q = common(bands)
        if l <= h:
            kept[i] = (l, h)
        else:
            rejected[str(i)] = [p, q]
            if len(rows) <= 16:
                conflicts.append(bands)
            if restores is not None:
                # Any successful deletion must break this particular contradiction.
                for j in sorted({p, q}):
                    x, y, _, _ = common(bands[:j] + bands[j + 1 :])
                    if x <= y:
                        restores[rows[j].name].append(i)
            size, c = consensus(bands)
            support[str(i)] = [size, None if c is None else str(c)]
    return kept, {
        "ranges": {str(k): vector(v) for k, v in kept.items()},
        "rejected": rejected,
        "consensus": support,
        "restored_without": restores,
        "core": core(rows, conflicts) if len(rows) <= 16 else None,
    }


def threshold(laws, rows, bits):
    """Bisection for the minimum common response factor over the whole grammar.
    An upper witness and a pair (possibly identical) per excluded program suffice.
    """
    data = []
    for law in laws:

        def coefficients(y, b, w, law=law):
            return y**law.k / w, (b / y) ** law.n if law.n else Q(0)

        pairs = []
        for row in rows:
            a, b = law.corners(row)
            pairs.append((coefficients(row.y[0], *b), coefficients(row.y[1], *a)))
        data.append(pairs)

    def check(f):
        failed = {}
        for i, law in enumerate(laws):
            u, v = f**law.k, f**law.n
            low = Q(0)
            high = None
            p = q = 0
            for j, ((a, b), (c, d)) in enumerate(data[i]):
                l, h = a * (1 - b * v) / u, c * (1 - d / v) * u
                if l > low:
                    low, p = l, j
                if high is None or high > h:
                    high, q = h, j
                if low > high:
                    failed[str(i)] = [p, q]
                    break
            else:
                return {"id": i, "range": vector((low, high))}
        return {"rejected": failed}

    left = Q(1)
    bad = check(left)
    if "id" in bad:
        return {"through": "1", **bad}
    right = Q(2)
    while "id" not in (good := check(right)):
        left, bad = right, good
        right *= 2
        require(right <= 2**64, "Слишком велик требуемый множитель")
    for _ in range(bits):
        mid = (left + right) / 2
        result = check(mid)
        if "id" in result:
            right, good = mid, result
        else:
            left, bad = mid, result
    return {"fails": str(left), "through": str(right), **bad, **good}


def root(law, corner, c):
    """Rational lower and upper bracketing of the unique positive response."""
    b, w = corner
    if c == 0:
        require(b > 0)
        return b, b
    left, right = b, max(b, Q(1))
    for _ in range(256):
        if law.rate(right, b, w) >= c:
            break
        left, right = right, right * 2
    else:
        raise ArithmeticError("Не найдена верхняя граница отклика")
    for _ in range(256):
        if left > 0 and (right - left) * 2**36 <= left:
            break
        mid = (left + right) / 2
        if law.rate(mid, b, w) < c:
            left = mid
        else:
            right = mid
    else:
        raise ArithmeticError("Недостаточно точности прогноза")
    return left, right


def prediction(law, band, row, margin):
    a, b = law.corners(row)
    low = root(law, a, band[0])
    high = root(law, b, band[1])
    return low[0] / margin, low[1] / margin, high[0] * margin, high[1] * margin


def score(laws, kept, row, margin):
    # All possible readouts lie in the outer bands. The inner bands give
    # a lower bound on the worst number of simultaneous survivors.
    forecasts = {str(i): prediction(laws[i], band, row, margin) for i, band in kept.items()}
    outer = [(a, d) for a, _, _, d in forecasts.values()]
    inner = [(b, c) for _, b, c, _ in forecasts.values()]
    low, _ = consensus(inner)
    high, _ = consensus(outer)
    count = sum(b < c or d < a for (a, b), (c, d) in combinations(outer, 2))
    return {
        "worst": [max(1, low), high],
        "disjoint": count,
        "bounds": {k: vector(v) for k, v in forecasts.items()},
    }


def choose(laws, kept, options, margin):
    if not options or len(kept) < 2:
        return None
    require(len(kept) <= 128, "Для планирования нужно сузить выбор до 128 моделей")
    results = {r.name: score(laws, kept, r, margin) for r in options}
    selected = min(
        results, key=lambda key: (results[key]["worst"][1], -results[key]["disjoint"], key)
    )
    worst = results[selected]["worst"][1]
    return {
        "selected": selected,
        "minimax": all(worst <= d["worst"][0] for k, d in results.items() if k != selected),
        "options": results,
    }


def study(spec, sample_text=None):
    p = read(spec)
    laws = generate(p)
    rows = list(p.train)
    require(len(laws) * (len(rows) + len(p.pool)) <= 100000, "Слишком много пар формула-наблюдение")
    kept, initial = fit(laws, rows, p.factor)
    steps = []
    pending = {r.name: r for r in p.pool}
    while pending:
        plan = choose(laws, kept, pending.values(), p.error * p.factor)
        # Reveal labels only AFTER selection. With ≤1 law left all
        # remaining tests are still required and use a fixed order.
        name = plan["selected"] if plan else min(pending)
        row = pending.pop(name)
        rows.append(row)
        new = {}
        for i, (l, h) in kept.items():
            a, b = laws[i].limits(row, p.factor)
            if max(a, l) <= min(b, h):
                new[i] = (max(a, l), min(b, h))
        steps.append({"plan": plan, "opened": name, "remaining": list(new)})
        kept = new
    if p.pool:
        final_kept, final = fit(laws, rows, p.factor)
        require(final_kept == kept)
    else:
        final = initial
    out = {
        "format": FORMAT,
        "input": spec,
        "laws": [law.describe(p.variables) for law in laws],
        "train": initial if p.pool else None,
        "tests": steps,
        "all": final,
        "threshold": threshold(laws, rows, p.bits),
        "next": choose(laws, kept, p.probes, p.error * p.factor),
    }
    if len(p.variables) == 2:
        groups = {}
        for i, item in enumerate(out["laws"]):
            groups.setdefault(",".join(item["slopes"]), []).append(i)
        out["asymptotes"] = {}
        for key, indices in groups.items():
            t = threshold([laws[i] for i in indices], rows, p.bits)
            t["id"] = indices[t["id"]]
            if "fails" in t:
                t["rejected"] = {str(indices[int(i)]): v for i, v in t["rejected"].items()}
            out["asymptotes"][key] = {"ids": indices, "threshold": t}
    if sample_text is not None:
        from .scaling_sample import sample

        out["sample_text"] = sample_text
        out["sample"] = sample(sample_text, p, laws, kept)
    return out
