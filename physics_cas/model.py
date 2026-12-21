"""Non-evaluating grammar for scalar and planar polynomial force laws."""

import re
import tomllib
from dataclasses import dataclass
from math import isfinite
from pathlib import Path

import sympy as sp

x, y, v, vx, vy, m = sp.symbols("x y v vx vy m")
# Keep the auxiliary variable distinct from a coefficient named rho in old models.
rho = sp.Symbol("rho", positive=True)
RADIUS_CONSTRAINT = rho**2 * (x**2 + y**2) - 1
RADIUS_RATE = -(x * vx + y * vy) * rho**3
Force = sp.Expr | tuple[sp.Expr, sp.Expr]


@dataclass(frozen=True)
class Dimension:
    mass: int
    length: int
    time: int

    def __mul__(self, other):
        return Dimension(self.mass + other.mass, self.length + other.length, self.time + other.time)

    def __pow__(self, power):
        return Dimension(self.mass * power, self.length * power, self.time * power)

    def __str__(self):
        return (
            " ".join(
                base if power == 1 else f"{base}^{power}"
                for base, power in zip("MLT", (self.mass, self.length, self.time))
                if power
            )
            or "1"
        )


MASS, LENGTH, TIME = Dimension(1, 0, 0), Dimension(0, 1, 0), Dimension(0, 0, 1)
VELOCITY = LENGTH * TIME**-1
FORCE = MASS * VELOCITY * TIME**-1
ENERGY = FORCE * LENGTH
LINE = ((x, v),)
PLANE = ((x, vx), (y, vy))


def axes(force: Force):
    """Iterate over (coordinate, velocity, force) triples in Cartesian order."""
    if isinstance(force, tuple):
        return tuple((q, u, f) for (q, u), f in zip(PLANE, force, strict=True))
    return ((x, v, force),)


def state_dimensions(pairs, inverse_radius=False) -> dict[sp.Symbol, Dimension]:
    state = {q: LENGTH for q, _ in pairs} | {u: VELOCITY for _, u in pairs}
    if inverse_radius:
        if pairs != PLANE:
            raise ValueError("Обратный радиус поддерживается только на плоскости.")
        state[rho] = LENGTH**-1
    return state


@dataclass(frozen=True)
class Model:
    force: Force
    parameters: dict[sp.Symbol, Dimension]
    degree: int
    values: dict[str, float]
    inverse_radius: bool = False

    @property
    def state(self) -> dict[sp.Symbol, Dimension]:
        return state_dimensions(
            PLANE if isinstance(self.force, tuple) else LINE, self.inverse_radius
        )

    def dimension_of(self, expr: sp.Expr) -> Dimension:
        """Infer the common dimension of all terms, including parameter factors."""
        dims = {m: MASS} | self.state | self.parameters
        result = None
        for powers, coeff in sp.Poly(expr, *dims, domain=sp.QQ).terms():
            if not coeff:
                continue
            got = Dimension(0, 0, 0)
            for dim, power in zip(dims.values(), powers):
                got *= dim**power
            if result is not None and got != result:
                raise ValueError(f"Размерности слагаемых {got} и {result} несовместимы в {expr}")
            result = got
        if result is None:
            raise ValueError("У нулевого выражения нет однозначной размерности.")
        return result

    def check(self, expr: sp.Expr, expected: Dimension):
        if expr != 0 and (actual := self.dimension_of(expr)) != expected:
            raise ValueError(f"Размерность {actual}, ожидается {expected} в {expr}")


def _component(source: str, state: dict[sp.Symbol, Dimension], params: dict) -> sp.Expr:
    """Parse one component, sharing parameter dimensions across all axes."""
    if not isinstance(source, str) or not source.strip() or len(source) > 512:
        raise ValueError("Нужна непустая сила, до 512 символов.")
    source = source.strip().replace("**", "^")
    if source == "0":
        return sp.S.Zero
    if source[0] not in "+-":
        source = "+" + source
    symbols = {str(symbol): symbol for symbol in state}
    force = sp.S.Zero
    parts = re.split(r"([+-])", source)
    for sign, term in zip(parts[1::2], parts[2::2]):
        name, *factors = [s.strip() for s in term.split("*")]
        if not re.fullmatch(r"[a-z][a-z0-9_]{0,30}", name) or name in symbols or name in ("m", "v"):
            raise ValueError(f"Ожидается имя коэффициента в {term!r}.")
        param = sp.Symbol(name)
        powers = dict.fromkeys(state, 0)
        for factor in factors:
            matched = re.fullmatch(r"([a-z]+)(?:\s*\^\s*([1-7]))?", factor)
            if not matched or matched[1] not in symbols:
                raise ValueError(
                    f"Неизвестный множитель {factor!r}. Допустимы {', '.join(symbols)}."
                )
            powers[symbols[matched[1]]] += int(matched[2] or "1")
        if sum(powers.values()) > 7:
            raise ValueError("Степень слагаемого силы должна быть не выше 7.")
        dim = FORCE
        monomial = param
        for symbol, power in powers.items():
            dim *= state[symbol] ** (-power)
            monomial *= symbol**power
        if params.setdefault(param, dim) != dim:
            raise ValueError(f"Для {name} нужны несовместимые размерности {params[param]} и {dim}.")
        force += monomial if sign == "+" else -monomial
    if not force:
        raise ValueError("Для нулевой компоненты запишите 0.")
    return force


def parse_force(
    source: str | list[str], *, inverse_radius=False
) -> tuple[Force, dict[sp.Symbol, Dimension]]:
    """A string represents 1D. An array contains the two Cartesian components."""
    params = {}
    if isinstance(source, list):
        if len(source) != 2:
            raise ValueError("Для плоской модели нужны две компоненты силы [Fx, Fy].")
        state = state_dimensions(PLANE, inverse_radius)
        fx, fy = (_component(item, state, params) for item in source)
        force = (fx, fy)
    else:
        force = _component(source, state_dimensions(LINE, inverse_radius), params)
    used = set().union(*(component.free_symbols for _, _, component in axes(force)))
    if set(params) - used:
        raise ValueError("Взаимное сокращение коэффициентов в силе. Упростите запись.")
    return force, params


def read_model(path: Path) -> Model:
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    if set(data) - {"force", "degree", "dimensions", "values", "inverse_radius"}:
        raise ValueError("Допустимые поля: force, degree, dimensions, values, inverse_radius.")
    inverse_radius = data.get("inverse_radius", False)
    if type(inverse_radius) is not bool:
        raise ValueError("Поле inverse_radius должно быть true или false.")
    force, params = parse_force(data.get("force"), inverse_radius=inverse_radius)
    degree = data.get("degree", 4)
    if type(degree) is not int or not 1 <= degree <= 8:
        raise ValueError("Степень поиска должна быть целым числом от 1 до 8.")
    checks, values = data.get("dimensions", {}), data.get("values", {})
    model = Model(force, params, degree, values, inverse_radius)
    for key, table in (("dimensions", checks), ("values", values)):
        if type(table) is not dict:
            raise ValueError(f"Поле {key} должно быть таблицей TOML.")
    for name, triple in checks.items():
        if (
            not isinstance(triple, list)
            or len(triple) != 3
            or any(type(i) is not int for i in triple)
        ):
            raise ValueError(f"{name}: ожидается тройка целых показателей [M,L,T].")
        actual = {str(s): d for s, d in ({m: MASS} | model.state | params).items()}.get(name)
        if actual is None:
            raise ValueError(f"В модели нет величины {name}.")
        if actual != Dimension(*triple):
            raise ValueError(f"{name}: задано {Dimension(*triple)}, из уравнения следует {actual}.")
    if values:
        if set(values) != {"m", *map(str, params)}:
            raise ValueError("Для фазового портрета нужны значения m и всех коэффициентов силы.")
        if (
            any(type(n) not in (float, int) or not isfinite(n) for n in values.values())
            or values["m"] <= 0
        ):
            raise ValueError("Параметры должны быть конечными числами, масса положительной.")
    for _, _, component in axes(force):
        model.check(component, FORCE)
    return model
