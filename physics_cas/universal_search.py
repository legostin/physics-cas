"""Search for laws transferable across complete systems with common calibrations."""

from .scaling_laws import box, generate, read, require
from .universal_fit import System, project

FORMAT = "physics-cas/universal/1"
MODES = ("fixed", "shared", "independent")


def parse(spec):
    require(
        isinstance(spec, dict)
        and "system" in spec
        and not {"train", "pool", "probes", "bits", "error"} & spec.keys()
    )
    keys = {k: v for k, v in spec.items() if k not in ("system", "shapes")}
    shapes = spec.get("shapes", [])
    require(
        isinstance(shapes, list)
        and all(m in ("monotone", "bounded", "baseline") for m in shapes)
        and len(shapes) == len(set(shapes))
    )
    raw = spec["system"]
    require(isinstance(raw, list) and 1 <= len(raw) <= 512)
    systems = []
    names = set()
    for s in raw:
        require(isinstance(s, dict) and set(s) == {"name", "part", "calibration", "rows"})
        name, part = s["name"], s["part"]
        require(
            isinstance(name, str)
            and name.isprintable()
            and 1 <= len(name) <= 64
            and name not in names
        )
        names.add(name)
        require(part in ("train", "test"))
        p = read({**keys, "train": s["rows"]})
        require(isinstance(s["calibration"], list) and len(s["calibration"]) == len(p.variables))
        scale = tuple(map(box, s["calibration"]))
        require(all(l <= 1 <= r for l, r in scale), "Каждая калибровка должна допускать единицу")
        systems.append(System(name, part, scale, p.train))
    require(any(s.part == "train" for s in systems))
    if shapes:
        require(
            len(p.variables) == 2
            and all(
                s.scale[0] == (1, 1) and all(r.x[0][0] == r.x[0][1] for r in s.rows)
                for s in systems
            )
        )
        require("baseline" not in shapes or p.units[0] == p.units[1])
    laws = generate(p)
    require(
        len(laws) * sum(len(s.rows) for s in systems) <= 2000000, "Слишком много формул и строк"
    )
    return p, laws, systems


def pack(cuts):
    return " ".join(",".join(f"{a}:{b}" for a, b in pairs) or "-" for pairs in cuts)


def unpack(value):
    return [
        [] if s == "-" else [list(map(int, p.split(":"))) for p in s.split(",")]
        for s in value.split()
    ]


def sweep(bands):
    """Find all components maximizing the number of compatible systems.
    Starts precede ends at a shared endpoint. Preserve isolated optima.
    """
    events = {}
    for a, b in bands.values():
        events.setdefault(a, [0, 0])[0] += 1
        events.setdefault(b, [0, 0])[1] += 1
    best = active = 0
    peaks = []
    for point, (starts, ends) in sorted(events.items()):
        active += starts
        if active > best:
            peaks = []
            best = active
        if active == best:
            if starts:
                left = point
            if ends:
                peaks.append((left, point))
        active -= ends
    return best, peaks


def stabbing(bands):
    """Shortest list of constants. Each pivot interval is disjoint from the others."""
    hits = {}
    last = None
    for name, (l, h) in sorted(bands.items(), key=lambda item: (item[1][1], item[0])):
        if last is None or l > last:
            last = h
            hits[name] = h
    return hits


def transfer_range(peaks, test):
    """All possible test counts while retaining the maximum on training systems."""
    counts = []
    for l, h in peaks:
        active = 0
        events = {l: [0, 0], h: [0, 0]}
        for u, v in test.values():
            if u <= h and l <= v:
                events.setdefault(max(u, l), [0, 0])[0] += 1
                events.setdefault(min(v, h), [0, 0])[1] += 1
        for x, (start, end) in sorted(events.items()):
            active += start
            counts.append(active)
            active -= end
            if x < h:
                counts.append(active)
    return [min(counts), max(counts)] if counts else None


def covered(bands, w):
    return [name for name, (l, h) in bands.items() if l <= w <= h]


def describe(bands, training, detail=False):
    train = {k: v for k, v in bands.items() if k in training}
    test = {k: v for k, v in bands.items() if k not in training}
    best, peaks = sweep(train)
    full, all_peaks = sweep(bands)
    pivots = stabbing(bands)
    w = sum(peaks[0]) / 2 if peaks else None
    hits = covered(test, w) if peaks else []
    result = {
        "individual": len(bands),
        "joint": full,
        "constants": len(pivots),
        "train": best,
        "frozen": len(hits) if peaks else None,
        "test_range": transfer_range(peaks, test),
        "refit": sweep(test)[0],
    }
    if detail:
        result.update(
            {
                "intervals": {k: [str(a), str(b)] for k, (a, b) in bands.items()},
                "plateaus": [list(map(str, p)) for p in peaks],
                "point": str(w) if peaks else None,
                "passed_train": covered(train, w) if peaks else [],
                "passed_test": hits,
                "partition": {k: str(v) for k, v in pivots.items()},
                "joint_point": str(all_peaks[0][0]) if full else None,
                "joint_hits": covered(bands, all_peaks[0][0]) if full else [],
            }
        )
    return result


def run(spec, saved=None):
    p, laws, systems = parse(spec)
    training = {s.name for s in systems if s.part == "train"}
    entries = []
    profiles = []
    for i, law in enumerate(laws):
        recorded = unpack(saved["laws"][i]["cuts"]) if saved is not None else [None] * len(systems)
        cuts = []
        bands = {mode: {} for mode in MODES}
        for system, evidence in zip(systems, recorded, strict=True):
            values, proof = project(law, system, p.factor, evidence)
            cuts.append(proof)
            for mode, band in zip(MODES, values, strict=True):
                if band is not None:
                    bands[mode][system.name] = band
        item = law.describe(p.variables)
        item["cuts"] = pack(cuts)
        item["degree"] = law.n or 1
        for mode in MODES:
            item[mode] = describe(bands[mode], training)
        entries.append(item)
        profiles.append(bands)

    def leaders(mode, field):
        top = max(e[mode][field] for e in entries)
        return [i for i, e in enumerate(entries) if e[mode][field] == top] if top else []

    # No use of test coverage in model selection. Grammar order breaks ties.
    selection = {}
    detailed = set()
    for mode in MODES:
        tied = leaders(mode, "train")
        winner = tied[0] if tied else None
        pooled = leaders(mode, "joint")
        selection[mode] = {"winner": winner, "train_ties": tied, "joint_ties": pooled}
        detailed.update(tied[:1] + pooled[:1])
    detail = {
        str(i): {mode: describe(profiles[i][mode], training, True) for mode in MODES}
        for i in sorted(detailed)
    }
    shapes = {}
    for mode in spec.get("shapes", []):
        if saved is not None:
            from .universal_audit import verify_shape

            shapes[mode] = saved["shapes"][mode]
            verify_shape(systems, p.factor, mode, shapes[mode])
        else:
            from .universal_shape import matrix, solve

            shapes[mode] = solve(*matrix(systems, p.factor, mode))
    return {
        "format": FORMAT,
        "input": spec,
        "laws": entries,
        "selection": selection,
        "details": detail,
        "shapes": shapes,
    }
