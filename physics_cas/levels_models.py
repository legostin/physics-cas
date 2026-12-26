"""Compile positive state accelerations, transition energies and comparison ratios."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .calibrate_models import ratio
from .contrast import dot
from .expressions import symbols
from .latent_models import axis


def check(ok, message="Проверьте постановку задачи levels"):
    if not ok:
        raise ValueError(message)


def number(v):
    check(isinstance(v, (str, int)) and not isinstance(v, bool))
    x = ratio(str(v))
    check(max(x.numerator.bit_length(), x.denominator.bit_length()) <= 1024)
    return x


def pair(v, keys):
    check(
        isinstance(v, list)
        and len(v) == 2
        and all(isinstance(k, str) and k in keys for k in v)
        and v[0] != v[1]
    )
    return tuple(v)


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def scale(c, v):
    return tuple(c * x for x in v)


@dataclass(frozen=True)
class Reading:
    top: tuple
    bottom: tuple

    def sides(self, lo, hi):
        return [
            (difference(scale(lo, self.bottom), self.top), Q(0)),
            (difference(self.top, scale(hi, self.bottom)), Q(0)),
        ]

    def value(self, point):
        return dot(self.top, point) / dot(self.bottom, point)


@dataclass(frozen=True)
class Problem:
    states: tuple
    masses: dict
    lines: dict
    forms: dict
    observed: dict
    targets: tuple
    opened: dict
    order: int
    precision: int
    joint_laws: bool

    @property
    def axes(self):
        return {s: axis(len(self.states), i) for i, s in enumerate(self.states)}


def interval(raw):
    check(isinstance(raw, list) and len(raw) == 2)
    lo, hi = map(number, raw)
    check(lo <= hi, "Нижняя граница больше верхней")
    return lo, hi


def parse(spec):
    check(
        isinstance(spec, dict)
        and {"states", "observations", "targets"}
        <= spec.keys()
        <= {
            "states",
            "observations",
            "targets",
            "lines",
            "reference",
            "opened",
            "order",
            "precision",
            "joint_laws",
        }
    )
    for name in ("states", "lines", "observations", "targets", "opened"):
        check(isinstance(spec.get(name, {}), dict))
    states = tuple(sorted(spec["states"]))
    check(2 <= len(states) <= 16)
    symbols(list(states) + list(spec.get("lines", {})))
    symbols(list(spec["observations"]) + list(spec["targets"]))
    check(1 <= len(spec["observations"]) <= 24 and 1 <= len(spec["targets"]) <= 16)
    check(len(spec.get("lines", {})) <= 24)
    masses = {k: number(spec["states"][k]) for k in states}
    check(min(masses.values()) > 0, "Для каждого состояния нужна положительная энергия покоя")
    basis = {k: axis(len(states), j) for j, k in enumerate(states)}
    if "reference" in spec:
        check(spec["reference"] in basis)
    lines = {}
    for name, raw in sorted(spec.get("lines", {}).items()):
        low, high = pair(raw, basis)
        a, b = masses[low], masses[high]
        check(b > a, "Линию задают от меньшей энергии к большей")
        row = difference(scale(b, basis[high]), scale(a, basis[low]))
        lines[name] = scale(1 / (b - a), row)
    rates = basis | lines

    def form(raw):
        check(isinstance(raw, dict) and raw.keys() <= basis.keys())
        return tuple(number(raw.get(k, "0")) for k in states)

    def parse_row(cfg, observation):
        check(isinstance(cfg, dict))
        kind = cfg.keys() - {"scale", "band"}
        check(("band" in cfg) == observation)
        s = number(cfg.get("scale", "1"))
        check(s > 0)
        if kind in ({"eta"}, {"ratio"}):
            function = next(iter(kind))
            left, right = pair(cfg[function], basis)
            a, b = basis[left], basis[right]
            if function == "ratio":
                return Reading(scale(s, a), b)
            return Reading(scale(2 * s, difference(a, b)), difference(a, scale(-1, b)))
        if kind == {"drift"}:
            check("reference" in spec, "Укажите опорное состояние reference")
            left, right = pair(cfg["drift"], rates)
            return Reading(
                scale(s, difference(rates[left], rates[right])), basis[spec["reference"]]
            )
        check(kind == {"numerator", "denominator"})
        top, bottom = form(cfg["numerator"]), form(cfg["denominator"])
        check(min(bottom) >= 0 and any(bottom), "Знаменатель должен быть положительным")
        return Reading(scale(s, top), bottom)

    forms = {
        k: parse_row(row, k in spec["observations"])
        for k, row in sorted((spec["observations"] | spec["targets"]).items())
    }
    observed = {k: interval(d["band"]) for k, d in sorted(spec["observations"].items())}
    opened = spec.get("opened", {})
    check("opened" not in spec or opened and opened.keys() <= spec["targets"].keys())
    opened = {k: interval(v) for k, v in sorted(opened.items())}
    order = spec.get("order", 4)
    precision = spec.get("precision", 0)
    check(type(order) is int and 0 <= order <= 7)
    check(type(precision) is int and 0 <= precision <= 96)
    joint = spec.get("joint_laws", False)
    check(type(joint) is bool)
    return Problem(
        states,
        masses,
        lines,
        forms,
        observed,
        tuple(sorted(spec["targets"])),
        opened,
        order,
        precision,
        joint,
    )
