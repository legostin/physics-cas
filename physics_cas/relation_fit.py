"""Fit one scale law or look for indistinguishable realizations of two laws."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .cone import maximize
from .contrast import dot
from .probe_poles import _pack
from .scale_laws import Observation, price
from .synthesis import vector


@dataclass(frozen=True)
class Band:
    observation: Observation
    low: Q
    high: Q
    offsets: tuple


@dataclass(frozen=True)
class Block:
    law: object
    observations: tuple
    count: int

    def column(self, kind, at):
        if kind == "profile":
            return (0,) * len(self.observations) + tuple(int(at == i) for i in range(self.count))
        return tuple(obs.evaluate(self.law, at) for obs in self.observations) + (0,) * self.count

    def start(self, width):
        knots = sorted({width, *(o.knot(self.law) for o in self.observations)} - {0})
        yield "curve", None
        for h in knots:
            yield "curve", h
        for j in range(self.count):
            yield "profile", j


def compile_problem(laws, readings, questions):
    """Rows of the master in terms of actual predictions and profile weights."""
    count = len(readings[0].offsets)
    obs = (
        (Observation(False, Q(0)),)
        + tuple(b.observation for b in readings)
        + tuple(o for o, _ in questions)
    )
    blocks = [Block(law, obs, count) for law in laws]
    n = len(obs) + count
    faces = []

    def band(terms, low, high):
        a = tuple(terms.get(j, Q(0)) for j in range(n * len(blocks)))
        faces.extend([(a, high), (tuple(-v for v in a), -low)])

    for i in range(len(blocks)):
        start = i * n
        band({start: 1}, Q(1), Q(1))
        if count:
            band({start + len(obs) + j: 1 for j in range(count)}, Q(1), Q(1))
        for j, row in enumerate(readings):
            terms = {start + len(obs) + k: -v for k, v in enumerate(row.offsets)}
            terms[start + j + 1] = 1
            band(terms, row.low, row.high)
    if questions:
        if len(laws) != 2:
            raise ValueError("Нужны две модели для проверки общего исхода")
        for j, (_, err) in enumerate(questions):
            k = 1 + len(readings) + j
            band({k: 1, k + n: -1}, -2 * err, 2 * err)
    return blocks, faces, n


def fit(width, laws, readings, questions=(), *, rounds=32):
    """Add true hinge columns until a primal witness or a global Farkas cut."""
    blocks, faces, n = compile_problem(laws, readings, questions)
    columns, index = [], []
    bounds = [b for _, b in faces]

    def add(i, kind, h):
        key = i, kind, h
        if key in index:
            raise ArithmeticError("Повтор нарушающего узла")
        col = blocks[i].column(kind, h)
        index.append(key)
        columns.append(tuple(dot(a[i * n : (i + 1) * n], col) for a, _ in faces))

    for i, block in enumerate(blocks):
        for kind, h in block.start(width):
            add(i, kind, h)
    for step in range(rounds + 1):
        ans = maximize(columns, bounds, [0] * len(columns))
        if ans.feasible:
            models = []
            for i, block in enumerate(blocks):
                values = [Q(0)] * n
                hinges, constant = [], Q(0)
                for (owner, kind, h), q in zip(index, ans.x, strict=True):
                    if i != owner or not q:
                        continue
                    if kind == "curve":
                        if h is None:
                            constant = q
                        else:
                            hinges.append(vector([h, q]))
                    for j, u in enumerate(block.column(kind, h)):
                        values[j] += q * u
                models.append(
                    {
                        "constant": str(constant),
                        "hinges": hinges,
                        "profile": vector(values[len(block.observations) :]),
                        "predictions": vector(values[1 : len(block.observations)]),
                    }
                )
            result = {"status": "WITNESS", "steps": step, "models": models}
            if questions:
                result["common"] = [
                    str(sum(Q(m["predictions"][len(readings) + j]) for m in models) / 2)
                    for j in range(len(questions))
                ]
            return result
        # A basic Farkas vector typically touches zero at the current
        # knots. Spend half its negative margin on a positive affine
        # majorant of the missing columns before asking for a new one.
        prices = list(ans.prices)
        stride = 2 * (len(readings) + 1 + int(bool(blocks[0].count)))
        slope = next(
            (
                j
                for j, r in enumerate(readings)
                if r.observation == Observation(False, None) and not any(r.offsets) and r.high > 0
            ),
            None,
        )
        for i in range(len(blocks)):
            pad = -ans.value / (2 * len(blocks))
            if slope is not None:
                pad /= 2
                j = i * stride + stride - 2 * (len(readings) - slope)
                prices[j] += pad / bounds[j]
            prices[i * stride] += pad
        weights = tuple(dot(prices, col) for col in zip(*(a for a, _ in faces), strict=True))
        proofs = []
        cuts = []
        for i, block in enumerate(blocks):
            sub = weights[i * n : (i + 1) * n]
            h, certificate = price(
                block.law, block.observations, sub[: len(block.observations)], width
            )
            if h is not None:
                cuts.append((i, h))
            if certificate is not None:
                profile = sub[len(block.observations) :]
                if any(p < 0 for p in profile):
                    raise ArithmeticError("Нарушено условие для общего профиля")
                proofs.append({**certificate, "profile": vector(profile)})
        if len(proofs) == len(blocks):
            result = {
                "status": "EXCLUDED",
                "steps": step,
                "dual": _pack(prices),
                "upper": str(dot(prices, bounds)),
                "functional": vector(weights),
                "proofs": proofs,
            }
            if questions:
                # Split the joint contradiction into a rule for real
                # readings, including the error of each future measurement.
                d = [prices[j] - prices[j + 1] for j in range(2 * stride, len(prices), 2)]
                norm = sum(map(abs, d))
                if norm:
                    error = dot(map(abs, d), (err for _, err in questions))
                    left = (-dot(prices[:stride], bounds[:stride]) - error) / norm
                    right = (
                        dot(prices[stride : 2 * stride], bounds[stride : 2 * stride]) + error
                    ) / norm
                    if left <= right:
                        raise ArithmeticError("Нет строгого разделения")
                    result["rule"] = {
                        "weights": vector(v / norm for v in d),
                        "first_min": str(left),
                        "second_max": str(right),
                        "error": str(error / norm),
                    }
            return result
        if not cuts or step == rounds:
            return {"status": "UNRESOLVED", "steps": step, "reason": "rounds" if cuts else "sign"}
        for i, h in cuts:
            add(i, "curve", h)
