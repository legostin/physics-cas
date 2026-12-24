"""Linear measurement frames and sparse signatures for a common latent subspace."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod

from .bridge_models import num
from .contrast import dot
from .expressions import symbols
from .implicit_models import monomials


def check(ok, message="Проверьте постановку задачи latent"):
    if not ok:
        raise ValueError(message)


def axis(n, j):
    return tuple(Q(k == j) for k in range(n))


def vector(raw, n):
    check(isinstance(raw, list) and len(raw) == n)
    return tuple(map(num, raw))


def band(raw):
    if isinstance(raw, str):
        return num(raw), Q(0)
    center, error = vector(raw, 2)
    check(error >= 0)
    return center, error


@dataclass(frozen=True)
class Row:
    name: str
    frame: tuple
    values: tuple

    def project(self, readings):
        return tuple(dot(col, readings) for col in zip(*self.frame, strict=True))


@dataclass
class Study:
    n: int
    rows: tuple
    effects: dict
    required: tuple
    size: int
    missing: tuple | None
    profile: tuple | None
    target: str | None
    anchor: str | None

    def supports(self):
        free = sorted(self.effects.keys() - set(self.required))
        for k in range(self.size + 1):
            for chosen in combinations(free, k):
                yield self.required + chosen


def synthesize(raw, rows):
    check(isinstance(raw, dict) and set(raw) == {"features", "degree"})
    features = raw["features"]
    check(isinstance(features, dict) and 1 <= len(features) <= 3)
    symbols(list(features))
    degree = raw["degree"]
    check(type(degree) is int and 1 <= degree <= 6)
    keys = sorted(features)
    table = {}
    for k in keys:
        values = features[k]
        check(isinstance(values, dict) and set(values) == {r.name for r in rows})
        table[k] = [num(values[r.name]) for r in rows]
    output = {}
    for exps in monomials(len(keys), degree):
        powers = dict(zip(keys, exps, strict=True))
        name = (
            "p_" + "_".join(f"{k}{j}" for k, j in powers.items() if j) if any(exps) else "constant"
        )
        check(name not in output)
        output[name] = tuple(
            (prod(table[k][i] ** j for k, j in powers.items()), Q(0)) for i in range(len(rows))
        )
    return output


def read(spec):
    check(
        isinstance(spec, dict)
        and {"axes", "rows"}
        <= set(spec)
        <= {
            "axes",
            "frames",
            "rows",
            "effects",
            "generate",
            "local",
            "terms",
            "always",
            "profile",
            "target",
            "anchor",
        }
    )
    symbols(spec["axes"])
    n = len(spec["axes"])
    check(2 <= n <= 7)
    maps = spec.get("frames", {})
    check(isinstance(maps, dict) and "identity" not in maps)
    symbols(list(maps))
    frames = {"identity": tuple(axis(n, j) for j in range(n))}
    for key, frame in maps.items():
        check(isinstance(frame, list) and 1 <= len(frame) <= 16)
        frames[key] = tuple(vector(v, n) for v in frame)
        check(all(any(v) for v in frames[key]))
    raw = spec["rows"]
    check(isinstance(raw, dict) and 1 <= len(raw) <= 32)
    symbols(list(raw))
    rows = []
    missing = None
    for name, entry in sorted(raw.items()):
        check(isinstance(entry, list) and len(entry) == 2)
        key, readings = entry
        check(isinstance(key, str) and key in frames)
        frame = frames[key]
        check(isinstance(readings, list) and len(readings) == len(frame))
        values = []
        for j, v in enumerate(readings):
            if v == "?":
                check(missing is None, "Оставьте одну величину для прогноза")
                missing = (name, j, frame[j])
                values.append((Q(0), Q(0)))
            else:
                values.append(band(v))
        rows.append(Row(name, frame, tuple(values)))
    effects = synthesize(spec["generate"], rows) if "generate" in spec else {}
    raw_effects = spec.get("effects", {})
    check(isinstance(raw_effects, dict))
    for key, record in sorted(raw_effects.items()):
        check(key not in effects and isinstance(record, dict) and record.keys() == raw.keys())
        effects[key] = tuple(band(record[r.name]) for r in rows)
    local = spec.get("local", [])
    symbols(local)
    check(set(local) <= raw.keys())
    for key in local:
        label = "on_" + key
        check(label not in effects)
        effects[label] = tuple((Q(r.name == key), Q(0)) for r in rows)
    symbols(list(effects))
    always = spec.get("always", [])
    symbols(always)
    check(set(always) <= effects.keys())
    terms = spec.get("terms", 0)
    check(
        type(terms) is int and 0 <= terms <= len(effects) - len(always) and terms + len(always) <= 6
    )
    check(sum(comb(len(effects) - len(always), k) for k in range(terms + 1)) <= 128)
    profile = None
    target = spec.get("target")
    anchor = spec.get("anchor")
    if "anchor" in spec:
        check(
            "profile" not in spec
            and isinstance(anchor, str)
            and anchor in always
            and missing is None
        )
        check(
            "target" not in spec
            or isinstance(target, str)
            and target in always
            and target != anchor
        )
        # The anchor is independently nonzero. Otherwise the zero normal can
        # spuriously solve the normalized inverse problem.
        check(
            any(
                abs(v) > e and all(col[i] == (0, 0) for k, col in effects.items() if k != anchor)
                for i, (v, e) in enumerate(effects[anchor])
            ),
            "Нужен отдельный ненулевой коэффициент опорного отклика",
        )
        if target is None:
            check(not any(e for _, e in effects[anchor]))
    elif "profile" in spec:
        profile = vector(spec["profile"], n)
        check(any(profile) and missing is None and isinstance(target, str) and target in effects)
    else:
        check("target" not in spec)
    return Study(n, tuple(rows), effects, tuple(always), terms, missing, profile, target, anchor)


def matrix(p, names):
    """Equation for each row is y.u - E.b + missing_reading = 0."""
    k = len(names)
    blocks = []
    for i, r in enumerate(p.rows):
        central = r.project(tuple(y for y, _ in r.values)) + tuple(
            -p.effects[name][i][0] for name in names
        )
        noises = []
        for f, (_, width) in zip(r.frame, r.values, strict=True):
            if width:
                noises.append((f + (Q(0),) * k, width))
        for j, name in enumerate(names):
            width = p.effects[name][i][1]
            if width:
                noises.append((axis(p.n + k, p.n + j), width))
        blocks.append((central, noises))
    return blocks
