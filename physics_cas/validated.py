"""Validated Taylor integration of explicit rational ODEs using outward fixed-point intervals."""

from dataclasses import dataclass

import sympy as sp

BITS = 128
UNIT = 1 << BITS


class Unresolved(ArithmeticError):
    """A proof of enclosure failed. This says nothing about whether a solution exists."""


@dataclass(frozen=True, slots=True)
class Interval:
    """Raw endpoints in units of 2^-BITS. No floating-point operations."""

    lo: int
    hi: int

    def __post_init__(self):
        if self.lo > self.hi or type(self.lo) is not int or type(self.hi) is not int:
            raise ValueError("Неверные границы двоичного интервала")
        if max(self.lo.bit_length(), self.hi.bit_length()) > 8192:
            raise Unresolved("Слишком широкая оценка при интегрировании")

    @classmethod
    def point(cls, q):
        if isinstance(q, int):
            return cls(q * UNIT, q * UNIT)
        if not isinstance(q, sp.Rational):
            raise TypeError("Ожидалось рациональное число")
        num, den = int(q.p) * UNIT, int(q.q)
        return cls(num // den, -(-num // den))

    @classmethod
    def root(cls, q, n):
        if q <= 0 or not isinstance(q, sp.Rational) or type(n) is not int or n < 1:
            raise ValueError("Нужен положительный рациональный подкоренной аргумент")
        num, den = int(q.p) << (BITS * n), int(q.q)
        v = int(sp.integer_nthroot(num // den, n)[0])
        return cls(v, v + int(v**n * den != num))

    def rational(self):
        return sp.Rational(self.lo, UNIT), sp.Rational(self.hi, UNIT)

    def hull(self, b):
        return Interval(min(self.lo, b.lo), max(self.hi, b.hi))

    def intersect(self, b):
        if self.hi < b.lo or b.hi < self.lo:
            raise ArithmeticError("Несовместимые оценки одной траектории")
        return Interval(max(self.lo, b.lo), min(self.hi, b.hi))

    def inflate(self):
        pad = 4 + (self.hi - self.lo) // 8
        return Interval(self.lo - pad, self.hi + pad)

    def inside(self, b):
        return b.lo < self.lo and self.hi < b.hi

    def __add__(self, b):
        if not isinstance(b, Interval):
            return NotImplemented
        return Interval(self.lo + b.lo, self.hi + b.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, b):
        if not isinstance(b, Interval):
            return NotImplemented
        candidates = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Interval(min(candidates) >> BITS, -((-max(candidates)) >> BITS))

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise Unresolved("Не исключён нуль знаменателя")
        return Interval(UNIT**2 // self.hi, -(-(UNIT**2) // self.lo))

    def divide(self, n):
        if n <= 0:
            raise ValueError("Нужен положительный делитель")
        return Interval(self.lo // n, -(-self.hi // n))


ZERO = Interval.point(0)
ONE = Interval.point(1)


class System:
    """Compile a rational vector field to shared scalar operations.

    The independent variable is the first input, with derivative one. Domain
    guards preserve restrictions which might otherwise disappear in algebra.
    """

    def __init__(self, axis, states, rates, outputs, positive=(), nonzero=()):
        self.inputs = (axis, *states)
        if len(set(self.inputs)) != len(self.inputs) or len(rates) != len(states):
            raise ValueError("Проверьте координаты и правые части системы")
        self.ops = []
        self.nodes = {s: i for i, s in enumerate(self.inputs)}
        self.rates = tuple(self._expr(v) for v in (1, *rates))
        self.rate_count = len(self.ops)
        self.positive = tuple(self._expr(v) for v in positive)
        self.nonzero = tuple(self._expr(v) for v in nonzero)
        self.guard_count = len(self.ops)
        self.outputs = {name: self._expr(v) for name, v in outputs.items()}

    def _op(self, code, a, b=None):
        key = (code, a, b)
        if key not in self.nodes:
            self.nodes[key] = len(self.inputs) + len(self.ops)
            self.ops.append(key)
        return self.nodes[key]

    def _power(self, base, k):
        if k == 0:
            return self._expr(1)
        if k < 0:
            return self._power(self._op("/", base), -k)
        if k == 1:
            return base
        half = self._power(base, k // 2)
        out = self._op("*", half, half)
        return self._op("*", out, base) if k % 2 else out

    def _expr(self, value):
        f = sp.sympify(value)
        if f not in self.nodes:
            if f.is_Rational:
                out = self._op("c", Interval.point(f))
            elif f.is_Mul or f.is_Add:
                out = self._expr(f.args[0])
                for u in f.args[1:]:
                    out = self._op("*" if f.is_Mul else "+", out, self._expr(u))
            elif f.is_Pow and f.exp.is_Integer:
                out = self._power(self._expr(f.base), int(f.exp))
            else:
                raise ValueError("Нужна рациональная функция известных переменных")
            self.nodes[f] = out
        return self.nodes[f]

    def _evaluate(self, initial, outputs=False):
        values = list(initial)
        if len(values) != len(self.inputs):
            raise ValueError("Неверная размерность начальных данных")
        for op, a, b in self.ops if outputs else self.ops[: self.guard_count]:
            if op == "c":
                v = a
            elif op == "+":
                v = values[a] + values[b]
            elif op == "*":
                v = values[a] * values[b]
            else:
                v = values[a].inverse()
            values.append(v)
        if any(values[i].lo <= 0 for i in self.positive):
            raise Unresolved("Не подтверждена положительность")
        if any(values[i].lo <= 0 <= values[i].hi for i in self.nonzero):
            raise Unresolved("Не исключён нуль ограничения")
        return values

    def observe(self, at, state):
        values = self._evaluate([Interval.point(at), *state], outputs=True)
        return {key: values[i] for key, i in self.outputs.items()}

    def coefficients(self, initial, degree):
        """Enclose y^(j)/j! for all starts in the given box, up to j=degree."""
        columns = [[v] for v in self._evaluate(initial)]
        n = len(self.inputs)
        for k in range(degree):
            if k:
                for j, (op, a, b) in enumerate(self.ops[: self.rate_count], n):
                    if op == "c":
                        v = ZERO
                    elif op == "+":
                        v = columns[a][k] + columns[b][k]
                    elif op == "*":
                        v = sum((columns[a][i] * columns[b][k - i] for i in range(k + 1)), ZERO)
                    else:
                        # The product of a and its reciprocal is identically one.
                        v = -columns[j][0] * sum(
                            (columns[a][i] * columns[j][k - i] for i in range(1, k + 1)), ZERO
                        )
                    columns[j].append(v)
            for j, i in enumerate(self.rates):
                columns[j].append(columns[i][k].divide(k + 1))
        return columns[1:n]

    def tube(self, at, state, step):
        """Strict inclusion excludes a first exit. Rational rates are smooth on this box."""
        axis = Interval.point(at).hull(Interval.point(at + step))
        span = ZERO.hull(Interval.point(step))
        box = state
        for _ in range(12):
            values = self._evaluate([axis, *box])
            image = [v + span * values[i] for v, i in zip(state, self.rates[1:], strict=True)]
            if all(x.inside(y) for x, y in zip(image, box, strict=True)):
                return [axis, *box]
            # Do not keep inflating already enclosed coordinates, in particular
            # the constant uncertain parameters on which the other rates depend.
            box = [
                y if x.inside(y) else x.hull(y).inflate() for x, y in zip(image, box, strict=True)
            ]
        raise Unresolved("Не подтверждено включение траектории на шаге")

    def advance(self, at, state, step, order):
        tube = self.tube(at, state, step)
        start = self.coefficients([Interval.point(at), *state], order - 1)
        remainder = self.coefficients(tube, order)
        dt = Interval.point(step)
        endpoint = []
        for index, terms in enumerate(start):
            bound = remainder[index][-1]
            for term in reversed(terms):
                bound = term + dt * bound
            endpoint.append(bound.intersect(tube[index + 1]))
        return endpoint


def integrate(system, start, state, targets, *, step, order=10, max_steps=1024):
    """Enclose point observations in either direction, bisecting unverified steps."""
    if type(order) is not int or not 2 <= order <= 20 or step <= 0:
        raise ValueError("Укажите положительный шаг и порядок от 2 до 20")
    start, step = map(_rational, (start, step))
    targets = set(map(_rational, targets))
    values = {}
    steps = []
    if start in targets:
        values[start] = system.observe(start, state)
    for sign in (1, -1):
        t = start
        current = state
        for target in sorted((x for x in targets if (x - start) * sign > 0), reverse=sign < 0):
            while t != target:
                if len(steps) >= max_steps:
                    raise Unresolved("Исчерпан лимит шагов")
                dt = sign * min(step, abs(target - t))
                for attempt in range(21):
                    try:
                        updated = system.advance(t, current, dt, order)
                        break
                    except Unresolved as exc:
                        if attempt == 20:
                            raise Unresolved(f"Шаг от {t} не подтверждён. {exc}") from exc
                        dt /= 2
                current = updated
                t += dt
                steps.append(str(dt))
            values[target] = system.observe(t, current)
    return values, steps


def _rational(q):
    if isinstance(q, sp.Rational) or type(q) is int:
        return sp.Rational(q)
    raise ValueError("Шаг, начальная точка и координаты должны быть рациональными")
