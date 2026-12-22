"""Exact cutting planes in calibration space with verifiable sparse duals."""

from fractions import Fraction as Q

from .cone import maximize
from .contrast import dot
from .profile_hull import mix, violations, witness
from .profile_models import check


def plus(a, b, k=Q(1)):
    return tuple(x + k * y for x, y in zip(a, b, strict=True))


def scale(a, k):
    return tuple(k * x for x in a)


class Task:
    """All unknowns are nonnegative shifts. Last variable is either a
    common extra tolerance or the value to predict above its physical floor.
    """

    def __init__(self, p, shape, rows, query=None, sign=-1):
        self.p = p
        self.shape = shape
        self.query = query
        self.rows = rows if query is None else (*rows, query)
        power = shape if type(shape) is int else 1
        self.left = tuple(r.x[0] ** power for r in self.rows)
        self.right = tuple(r.x[1] ** power for r in self.rows)
        self.base = tuple(b[0] for b in p.bounds)
        self.n = len(self.base) + 1
        self.zero = (Q(0),) * self.n
        self.goal = (*self.zero[:-1], Q(sign))
        self.floor = (
            Q(0)
            if query is None
            else sum(
                (min(a * l, a * h) for a, (l, h) in zip(query.coeff, p.bounds, strict=True)), Q(0)
            )
        )
        # Each endpoint has a constant term and a linear part.
        self.lower = []
        self.upper = []
        for i, r in enumerate(self.rows):
            bias = dot(r.coeff, self.base)
            coef = scale(r.coeff, -1)
            upper = scale(r.upper, -1)
            high_bias = dot(r.upper, self.base)
            if i == len(rows):
                a = (self.floor - bias, (*coef, Q(1)))
                b = a
            else:
                l, h = r.y
                if query is None:
                    a = (l - bias, (*coef, -r.weight))
                    b = (h - high_bias, (*upper, r.weight))
                else:
                    a = (l - bias - p.extra * r.weight, (*coef, Q(0)))
                    b = (h - high_bias + p.extra * r.weight, (*upper, Q(0)))
            self.lower.append(a)
            self.upper.append(b)
        self.lower.append((Q(0), self.zero))  # origin at index -1
        self.constraints = {}
        for i, (l, h) in enumerate(p.bounds):
            self.constraints[("cap", i)] = (tuple(Q(int(j == i)) for j in range(self.n)), h - l)
        for i, (v, t) in enumerate(p.limits):
            self.constraints[("bound", i)] = ((*v, Q(0)), t - dot(v, self.base))
        self.caps = list(self.constraints)
        self.open = False
        if query is not None:
            k = len(rows)
            if shape == "linear":
                self.caps.append(("ray", 0, k))
            elif shape == "zero":
                self.caps.append(("zero", k))
            else:
                i = max(range(k), key=self.left.__getitem__)
                if self.left[i] >= self.right[k]:
                    self.caps.append(("line", i, k))
                elif shape == "rising":
                    self.open = True
                else:
                    self.caps.append(("line", i, -1, k))

    def values(self, point):
        return (
            [a + dot(v, point) for a, v in self.lower[:-1]],
            [b + dot(v, point) for b, v in self.upper],
        )

    def facet(self, code):
        check(len(code) >= 2 and all(type(i) is int for i in code[1:]))
        if code in self.constraints:
            return self.constraints[code]
        kind, i, *indices = code
        check(type(i) is int and 0 <= i < len(self.rows))
        if kind == "span":
            check(not indices)
            a, v = self.lower[i]
            b, w = self.upper[i]
            return plus(v, w, -1), b - a
        if kind == "zero":
            check(self.shape == "zero" and not indices)
            a, v = self.lower[i]
            return v, -a
        if kind == "ray":
            check(self.shape == "linear" and len(indices) == 1)
            j = indices[0]
            check(type(j) is int and 0 <= j < len(self.rows))
            a, v = self.lower[j]
            b, w = self.upper[i]
            t = self.left[i] / self.right[j]
            return plus(scale(v, t), w, -1), b - t * a
        check(kind == "line" and len(indices) in (1, 2))
        b, w = self.upper[i]
        x = self.left[i]
        j = indices[0]
        check(type(j) is int and -1 <= j < len(self.rows))
        a, v = self.lower[j]
        start = self.right[j] if j != -1 else Q(0)
        if len(indices) == 1:
            check(start <= x)
        else:
            k = indices[1]
            check(type(self.shape) is int and type(k) is int and 0 <= k < len(self.rows))
            t = mix(start, self.right[k], x)
            c, u = self.lower[k]
            a, v = t * a + (1 - t) * c, plus(scale(v, t), u, 1 - t)
        return plus(v, w, -1), b - a

    def solve(self):
        check(not (self.open and self.goal[-1] > 0))
        codes = list(self.caps)
        for _ in range(1024):
            if codes:
                faces = [self.facet(c) for c in codes]
                cols = tuple(zip(*(c for c, _ in faces), strict=True))
                sol = maximize(cols, [b for _, b in faces], self.goal)
                point = sol.x
                proof = [[list(c), str(v)] for c, v in zip(codes, sol.prices, strict=True) if v]
                if not sol.feasible:
                    return {"conflict": proof}
            else:
                point = self.zero
                proof = []
            cuts = sorted(violations(self, point), reverse=True)[:3]
            if not cuts:
                return {"point": list(map(str, point)), "dual": proof}
            for _, c in cuts:
                check(c not in codes, "Повтор сечения")
                codes.append(c)
        raise ArithmeticError("Больше 1024 шагов уточнения профиля")

    def validate(self, item):
        valid = "conflict" not in item
        check(set(item) == ({"point", "dual"} if valid else {"conflict"}))
        if valid:
            check(
                isinstance(item["point"], list) and all(isinstance(a, str) for a in item["point"])
            )
            x = tuple(map(Q, item["point"]))
            check(list(map(str, x)) == item["point"])
            check(len(x) == self.n and min(x) >= 0)
            check(all(dot(row, x) <= rhs for row, rhs in self.constraints.values()))
            curve = witness(self, x)
        prices = item["dual" if valid else "conflict"]
        check(isinstance(prices, list))
        v = self.zero
        total = Q(0)
        for code, raw in prices:
            check(isinstance(raw, str) and isinstance(code, list))
            w = Q(raw)
            check(w > 0 and str(w) == raw)
            row, rhs = self.facet(tuple(code))
            v = plus(v, row, w)
            total += w * rhs
        target = self.goal if valid else self.zero
        check(all(a >= b for a, b in zip(v, target, strict=True)), "Неполная двойственная оценка")
        if not valid:
            check(total < 0, "Нет доказанного противоречия")
            return None
        check(total == dot(self.goal, x), "Не достигнута оценка")
        return curve

    def calculate(self, saved=None, *, details=True):
        proof = self.solve() if saved is None else saved["proof"]
        curve = self.validate(proof)
        result = {"proof": proof, "value": None}
        if details:
            # A sufficient set of rows for the bound, with calibration priors retained.
            prices = proof["dual" if curve is not None else "conflict"]
            used = {
                i
                for code, _ in prices
                if code[0] not in ("cap", "bound")
                for i in code[1:]
                if i >= 0
            }
            result["support"] = [self.rows[i].name for i in sorted(used)]
        if curve is None:
            return result
        x = tuple(map(Q, proof["point"]))
        result["value"] = str(x[-1] + self.floor)
        if details:
            result["profile"] = curve
            result["parameters"] = dict(
                zip(self.p.names, map(str, plus(self.base, x[:-1])), strict=True)
            )
        return result
