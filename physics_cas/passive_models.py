"""Synchronous records from delayed linear sensors on autonomous systems."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .bridge_models import num
from .expressions import symbols


def check(ok, msg="Проверьте временные ряды или свидетельство passive"):
    if not ok:
        raise ValueError(msg)


def integer(v, lo=0, hi=128):
    check(type(v) is int and lo <= v <= hi)
    return v


def nonnegative(v):
    x = num(v)
    check(x >= 0)
    return x


def vector(v, n):
    check(isinstance(v, list) and len(v) == n)
    return tuple(map(num, v))


@dataclass(frozen=True)
class Candidate:
    name: str
    transition: tuple
    sensors: dict
    limit: Q
    propagation: Q
    calibration: Q

    @property
    def ids(self):
        return tuple(range(len(self.transition)))


@dataclass(frozen=True)
class Signal:
    channels: tuple
    series: dict
    error: Q
    shifts: tuple
    tests: tuple
    models: tuple
    sinusoid: bool
    fine: dict | None

    @property
    def data(self):
        return [
            (c, i, y) for c in self.channels for i, y in enumerate(self.series[c]) if y is not None
        ]


def candidate(raw, channels):
    keys = {"name", "transition", "sensors", "limit"}
    check(isinstance(raw, dict) and keys <= set(raw) <= keys | {"propagation", "calibration"})
    mat = raw["transition"]
    sensors = raw["sensors"]
    check(isinstance(mat, list) and 1 <= len(mat) <= 8)
    n = len(mat)
    check(isinstance(sensors, dict) and set(sensors) == set(channels))
    rows = {}
    for c in channels:
        v = sensors[c]
        check(isinstance(v, list) and len(v) == 2)
        rows[c] = (integer(v[0], 0, 32), vector(v[1], n))
    limit = num(raw["limit"])
    check(limit > 0)
    return Candidate(
        raw["name"],
        tuple(vector(r, n) for r in mat),
        rows,
        limit,
        nonnegative(raw.get("propagation", "0")),
        nonnegative(raw.get("calibration", "0")),
    )


def read(spec):
    check(
        isinstance(spec, dict)
        and {"series", "error"}
        <= set(spec)
        <= {"series", "error", "shifts", "tests", "models", "sinusoid", "lift", "fine"}
    )
    series = spec["series"]
    check(isinstance(series, dict) and 1 <= len(series) <= 6)
    symbols(list(series))
    # JSON reports sort keys. Use the same order for fresh and replayed inputs.
    channels = tuple(sorted(series))
    data = {}
    for c in channels:
        values = series[c]
        check(isinstance(values, list) and 1 <= len(values) <= 96)
        data[c] = tuple(None if v == "?" else num(v) for v in values)
        check(any(v is not None for v in data[c]))
    check(sum(map(len, data.values())) <= 128)
    tests = []
    labels = []
    raw = spec.get("tests", [])
    check(isinstance(raw, list) and len(raw) <= 24)
    seen = set()
    for row in raw:
        check(isinstance(row, list) and len(row) == 4)
        name, c, t, val = row
        labels.append(name)
        check(c in channels and integer(t) >= len(data[c]) and (c, t) not in seen)
        seen.add((c, t))
        tests.append((name, c, t, None if val == "?" else num(val)))
    symbols(labels)
    shifts = []
    raw = spec.get("shifts", [[0, 1, 2]])
    check(isinstance(raw, list) and len(raw) <= 20)
    for item in raw:
        check(isinstance(item, list) and 2 <= len(item) <= 6)
        offsets = tuple(integer(v, 0, 95) for v in item)
        check(offsets[0] == 0 and tuple(sorted(set(offsets))) == offsets and offsets not in shifts)
        shifts.append(offsets)
    raw = spec.get("models", [])
    check(isinstance(raw, list) and len(raw) <= 12)
    models = tuple(candidate(m, channels) for m in raw)
    symbols([m.name for m in models])
    wave = spec.get("sinusoid", False)
    check(type(wave) is bool and (shifts or models or wave))
    if wave:
        check(
            all(len(seq) >= 4 and None not in seq for seq in data.values()),
            "Для подбора моды нужны полные ряды длины от четырёх",
        )
    fine = None
    if "fine" in spec:
        f = spec["fine"]
        check(wave and isinstance(f, dict) and set(f) == {"factor", "series"})
        step = integer(f["factor"], 2, 32)
        check(
            step & (step - 1) == 0
            and isinstance(f["series"], dict)
            and set(f["series"]) == set(channels)
        )
        fine = {"factor": step, "series": {}}
        for c, seq in data.items():
            vals = f["series"][c]
            check(isinstance(vals, list) and len(seq) * step <= len(vals) <= 512)
            raw = tuple(map(num, vals))
            known = dict(enumerate(seq)) | {t: v for _, key, t, v in tests if c == key}
            check(
                all(known.get(i) == y for i, y in enumerate(raw[::step])),
                "Узлы частой сетки должны совпадать с открытыми отсчётами",
            )
            fine["series"][c] = raw
    return Signal(
        channels, data, nonnegative(spec["error"]), tuple(shifts), tuple(tests), models, wave, fine
    )
