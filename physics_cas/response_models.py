"""Compile different second-order systems to one signed source-to-readout response."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations

import sympy as sp

from . import feedback, lab, waves
from .bridge_models import num
from .drive_models import check, integer
from .enclose_family import Band
from .expressions import Expressions, symbols
from .feedback_models import read as feedback_input
from .passive_models import vector
from .waves_models import labels
from .waves_models import read as waves_input

q, z, k, w = sp.symbols("q z k w")
ZERO = Band(Q(0), Q(0))
ONE = Band(Q(1), Q(1))


def interval_det(A):
    n = len(A)
    total = ZERO
    for perm in permutations(range(n)):
        sign = (-1) ** sum(i > j for a, i in enumerate(perm) for j in perm[a + 1 :])
        term = ONE
        for i, j in enumerate(perm):
            term = term * A[i][j]
        total = total + term.scale(sign)
    return total


def constant(v):
    return Band(Q(v), Q(v))


def stiffness(raw):
    """Recover a representative and unconditional boxes of the same coefficients."""
    data = raw["model"]
    terms = []
    if raw["engine"] == "waves":
        r = waves.study(data)
        p = waves_input(data)
        check(r["family"]["compatible"], "Нет совместимой волновой модели")
        n = p.size
        for t, (power, h) in enumerate(p.terms):
            if h:
                continue
            rows = r["family"]["outputs"]
            terms.append(
                (
                    power,
                    [
                        (row["representative"][n * t : n * t + n], row["ranges"][n * t : n * t + n])
                        for row in rows
                    ],
                )
            )
    else:
        r = feedback.study(data)
        check("entries" in r, "Нет матричного решения feedback")
        p = feedback_input(data)
        n = len(p.fields)
        rows = []
        for i in range(n):
            ids = [p.index(i, j) for j in range(n)]
            rows.append(
                (
                    [r["fit"]["point"][j] for j in ids],
                    [r["entries"][p.names[j]]["range"] for j in ids],
                )
            )
        terms.append((0, rows))
    check(1 <= n <= 4)
    K = sp.zeros(n)
    boxes = []
    for power, rows in terms:
        K += sp.Matrix([list(map(Q, row)) for row, _ in rows]) * q**power
        if raw.get("envelope", True):
            check(
                all(v is not None for _, r in rows for v in r), "Не ограничен коэффициент оператора"
            )
            boxes.append((power, [[Band.parse(v) for v in r] for _, r in rows]))
    return K + w**2 * sp.eye(n), boxes, ()


def lagrangian(data, params):
    check(
        set(data) <= {"kind", "variables", "parameters", "lagrangian", "degree"}
        and data["kind"] == "lagrangian",
        "Нужен линейный режим уравнений Лагранжа",
    )
    names = symbols(data.get("parameters", []))
    check(
        set(names) <= set(params) | {q, k}
        and not set(symbols(data["variables"])) & {q, k, w, z, *params}
    )
    check(1 <= len(data["variables"]) <= 4)
    *_, guards, action = lab._model(data, {})
    check(all(g.free_symbols <= {q, k} for g in guards))
    M = sp.Matrix(action.hessian)
    K = -action.force.jacobian(action.q)
    G = -action.force.jacobian(action.v)
    check(
        (action.force + K * sp.Matrix(action.q) + G * sp.Matrix(action.v)).expand()
        == sp.zeros(len(action.q), 1)
    )
    A = K + w * G + w**2 * M
    check(A.free_symbols <= {w, q, k, *params} and not M.det().free_symbols - {q, k})
    check(M == M.T and K == K.T and G == -G.T)
    return A, [], tuple(guards)


def even(expr, params, square):
    # Convert only even powers, without choosing signs of square roots.
    bases = (k, w, *square)
    targets = (q, -z, *square)
    check(expr.is_polynomial(q, k, w, *params), "Нужен полиномиальный оператор")
    result = sp.S.Zero
    for powers, c in sp.Poly(expr, *bases).terms():
        check(
            all(d % 2 == 0 for d in powers),
            "Отклик должен быть чётным по k, частоте и квадратным параметрам",
        )
        result += c * sp.prod(x ** (d // 2) for x, d in zip(targets, powers, strict=True))
    return result.expand()


@dataclass
class Model:
    name: str
    engine: str
    n: int
    params: tuple
    bounds: tuple
    squared: tuple
    top: sp.Expr
    bottom: sp.Expr
    mass: sp.Expr
    scales: tuple
    boxes: list
    source: tuple
    readout: tuple
    slack: Q
    scope: str
    guards: tuple

    def show(self):
        R = sp.cancel(self.top / self.bottom)
        _, D = R.as_numer_denom()
        return {
            "engine": self.engine,
            "scope": self.scope,
            "fields": self.n,
            "parameters": [str(t) for t in self.params],
            "squared": list(map(str, self.squared)),
            "numerator": str(sp.factor(self.top)),
            "determinant": str(sp.factor(self.bottom)),
            "mass": str(sp.factor(self.mass)),
            "guards": list(map(str, self.guards)),
            "response": str(sp.factor(R)),
            "order": int(sp.degree(D, z)),
            "cancelled": str(sp.factor(sp.gcd(self.top, self.bottom))),
        }

    def enclosure(self, a, b):
        """Outward rational bound over the original coefficient boxes, at one point."""
        if not self.boxes:
            return None
        l, t, j, y = self.scales
        base = [
            [
                sum((block[r][c].scale((a * l * l) ** power) for power, block in self.boxes), ZERO)
                - constant(b * t * t * (r == c))
                for c in range(self.n)
            ]
            for r in range(self.n)
        ]
        det = interval_det(base)
        if det.contains(0):
            raise Pole
        total = ZERO
        for i, weight in enumerate(self.readout):
            for h, force in enumerate(self.source):
                if force * weight:
                    minor = [
                        [v for u, v in enumerate(row) if u != i]
                        for vrow, row in enumerate(base)
                        if vrow != h
                    ]
                    total = total + interval_det(minor).scale(weight * force * (-1) ** (i + h))
        return (total * Band(1 / det.hi, 1 / det.lo)).scale(y / j)


class Pole(ValueError):
    pass


def model(name, raw):
    required = {"engine", "model", "source", "readout", "units"}
    check(
        isinstance(raw, dict)
        and required <= set(raw) <= required | {"scales", "slack", "bounds", "squared", "envelope"}
    )
    engine = raw["engine"]
    check(engine in ("lab", "feedback", "waves"))
    scales = vector(raw.get("scales", ["1"] * 4), 4)
    check(min(scales) > 0)
    l, t, j, y = scales
    slack = num(raw.get("slack", "0"))
    check(slack >= 0)
    limits = raw.get("bounds", {})
    params = symbols(labels(limits))
    check(len(params) <= 4 and not set(params) & {q, k, z, w})
    square = symbols(raw.get("squared", []))
    check(set(square) <= set(params))
    bounds = tuple(vector(limits[str(p)], 2) for p in params)
    check(
        all(
            a <= b and (p not in square or a >= 0) for p, (a, b) in zip(params, bounds, strict=True)
        )
    )
    if engine == "lab":
        check("envelope" not in raw)
        A, boxes, guards = lagrangian(raw["model"], params)
        scope = "action"
    else:
        check(not params and type(raw.get("envelope", True)) is bool)
        A, boxes, guards = stiffness(raw)
        scope = "outer" if raw.get("envelope", True) else "representative"
    n = A.rows
    source = vector(raw["source"], n)
    readout = vector(raw["readout"], n)
    check(any(source) and any(readout))
    # det(A+bc^t)-det(A)=c^t adj(A)b, including non-minimal realizations.
    det = A.det(method="berkowitz")
    top = (A + sp.Matrix(source) * sp.Matrix([readout])).det(method="berkowitz") - det

    def convert(f):
        return even(f, params, square).subs({q: q * l**2, z: z * t**2}).expand()

    N = convert(top) * y / j
    D = convert(det)
    check(D != 0 and sp.degree(D, z) == n)
    for f in (N, D):
        check(
            not params or sp.Poly(f, *params).total_degree() <= 1,
            "Числитель и определитель должны быть аффинны по неизвестным параметрам",
        )
    guards = tuple(v.subs({q: q * l**2, k: k * l}) for v in guards)
    check(
        all(sp.cancel(t.subs(q, k**2)) != 0 for t in guards), "Лагранжиан вне области определения"
    )
    mass = (-1) ** n * D.coeff(z, n)
    check(mass.free_symbols <= {q})
    return Model(
        name,
        engine,
        n,
        params,
        bounds,
        square,
        N,
        D,
        mass,
        scales,
        boxes,
        source,
        readout,
        slack,
        scope,
        guards,
    )


@dataclass
class Experiment:
    models: dict
    lines: dict
    points: dict
    data: dict
    opened: dict
    budget: int


def read(spec):
    check(
        isinstance(spec, dict)
        and {"models"} <= set(spec) <= {"models", "lines", "points", "budget", "data", "opened"}
    )
    raw = spec["models"]
    check(2 <= len(raw) <= 6)
    models = {}
    units = None
    for name in labels(raw):
        item = raw[name]
        u = item["units"]
        check(
            isinstance(u, list)
            and len(u) == 2
            and all(
                isinstance(a, list)
                and len(a) == 4
                and all(type(v) is int and abs(v) <= 16 for v in a)
                for a in u
            )
        )
        check(units is None or u == units, "Разные размерности источника или наблюдаемой")
        units = u
        models[name] = model(name, item)
    lines = spec.get("lines", {})
    check(len(lines) <= 6)
    curves = {name: Expressions((q,)).parse(lines[name]) for name in labels(lines)}
    check(all(v.is_polynomial(q) and (not v or sp.degree(v, q) <= 4) for v in curves.values()))
    points = {}
    for name in labels(spec.get("points", {})):
        row = spec["points"][name]
        check(isinstance(row, list) and len(row) == 4)
        a, b, e = map(num, row[:3])
        check(a >= 0 and b >= 0 and e >= 0)
        points[name] = (a, b, e, integer(row[3], 1, 10000))
    check(len(points) <= 24)

    def values(key):
        entries = spec.get(key, {})
        check(set(labels(entries)) <= set(points))
        return {s: num(entries[s]) for s in sorted(entries)}

    data, opened = values("data"), values("opened")
    check(not set(data) & set(opened))
    return Experiment(
        models, curves, points, data, opened, integer(spec.get("budget", 0), 0, 10000)
    )
