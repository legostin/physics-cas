"""Ring identities and exact finite witnesses for compiled observation maps."""

from fractions import Fraction as Q

import sympy as sp

from . import orbit
from .coherence_lean import Proof as Base
from .synthesis_lean import _real

LEMMAS = tuple(
    "OrbitLaw." + k
    for k in ("realize", "ray", "contrast", "rescale", "transfer", "material", "fractional", "span")
) + ("Calibrate.product", "Calibrate.lower", "Campaign.error")
BAND_LEMMAS = tuple(
    "OrbitLaw." + name
    for name in ("observed", "secant", "band", "rectangle", "segment", "proxy", "overlap")
)
RELEASE_LEMMAS = tuple(
    "OrbitLaw." + name for name in ("recover", "normalize", "ratioSegment", "release")
)


def expr(f, env):
    """Only emit numeric literals, operators, and locally generated binders."""
    if f.is_Rational:
        return _real(Q(f))
    if f.is_Symbol:
        return env[f]
    if f.is_Add or f.is_Mul:
        op = " + " if f.is_Add else " * "
        return "(" + op.join(expr(a, env) for a in f.args) + ")"
    if f.is_Pow and f.exp.is_Integer and f.exp > 0:
        return f"({expr(f.base, env)} ^ {int(f.exp)})"
    raise ValueError("Требуется полином над рациональными числами")


def lin(row, x):
    return (
        " + ".join(f"{_real(a)} * {_real(v)}" for a, v in zip(row, x, strict=True) if a and v)
        or "(0 : ℝ)"
    )


class Proof(Base):
    def ring(self, env, identity):
        args = " ".join(env.values())
        fact = f"∀ {args} : ℝ, {identity}"
        if fact not in self.checked:
            self.checked.add(fact)
            self.claim(fact, f"intro {args}\n  ring")

    def derivative(self, p, keys, d):
        env = {v: f"x{i}" for i, v in enumerate(p.variables)}
        for key in keys:
            f = p.functions[key]
            terms = [
                f"{expr(a, env)} * {expr(f.diff(v), env)}"
                for a, v in zip(d, p.variables, strict=True)
                if a and f.has(v)
            ]
            self.ring(env, (" + ".join(terms) or "(0 : ℝ)") + " = 0")

    def motion(self, p, keys, s, sub, targets, sources):
        env = {v: f"x{i}" for i, v in enumerate(p.variables)}
        if s is not None:
            env[s] = "t"
        shifted = env | {v: expr(f, env) for v, f in sub.items()}

        def identity(f, change):
            self.ring(env, f"{expr(f, shifted)} - {expr(f, env)} = {expr(change, env)}")

        for k in keys:
            identity(p.functions[k], sp.S.Zero)
        for k, v in targets.items():
            identity(p.functions[k], v)
        for k, v in sources.items():
            identity(p.sources[k], v)

    def strict(self, a, b):
        self.number(f"{_real(a)} < {_real(b)}")

    def translation(self, p, rows, h, g, values, gains):
        for k, v in p.charges.items():
            self.number(f"{_real(g)} + ({lin(v, h)}) = {_real(gains[k])}")
        for k, v in rows.items():
            self.number(f"({lin(v, h)}) = {_real(values[k])}")

    def products(self, p):
        from .contrast import dot

        env = {v: f"x{i}" for i, v in enumerate(p.variables)}
        factors = {}
        d = p.variables[: len(p.table.channels) - len(p.drivers)]
        for name, shift in p.shifts.items():
            t = sp.Symbol(name)
            factor = sp.Rational(shift.center) + sp.Rational(shift.radius) * t
            factors[name] = factor * dot(p.drivers[name], d)
            for target, product in shift.products.items():
                f = expr(p.functions[target], env)
                self.ring(env, f"{expr(factor, env)} * {f} = {expr(p.functions[product], env)}")
        for k, item in p.combinations.items():
            value = sum(sp.Rational(c) * factors[j] for j, c in item["weights"].items())
            lhs = p.sources[item["source"]] * value
            self.ring(env, f"{expr(lhs, env)} = {expr(p.functions[k], env)}")

    def rounded(self, value, upper):
        if value != upper:
            self.number(f"{_real(value)} ≤ {_real(upper)}")

    def quotient(self, a, b, item, lo, hi):
        for x in (a, b):
            for y in (item.lo, item.hi):
                z = f"({_real(y)} / {_real(x)})"
                self.number(f"{_real(lo)} ≤ {z} ∧ {z} ≤ {_real(hi)}")

    def readings(self, strips, w):
        for item in strips:
            x, y = item.factors(w)
            val = f"{_real(x)} * {_real(y)}"
            self.number(
                f"{_real(item.lo)} * {_real(w[-1])} ≤ {val} ∧ {val} ≤ {_real(item.hi)} * {_real(w[-1])}"
            )

    def segment(self, parts):
        for a, b, c in parts:
            self.number(f"0 ≤ {_real(a)} ∧ 0 ≤ {_real(b)} ∧ 0 ≤ {_real(c)}")

    def measured(self, p, k, d, b, c, w):
        # Verify the identity after substitution of the full source law.
        # Reduce linear combinations of measured functions in Python first.
        env = {v: f"x{i}" for i, v in enumerate(p.variables)}

        def combine(weights):
            return sp.expand(
                sum((sp.Rational(v) * p.functions[j] for j, v in weights.items() if v), sp.S.Zero)
            )

        lhs = expr(p.functions[k] - combine(d), env)
        self.ring(
            env,
            f"{expr(combine(w), env)} * {lhs} + {expr(combine(b), env)} * {expr(combine(c), env)} = 0",
        )

    def model(self, p, x, model, ratios):
        g, d = Q(model["universal"]), Q(model["denominator"])
        self.number(f"0 < {_real(d)}")
        for k, row in p.charges.items():
            self.number(f"{_real(g)} + ({lin(row, x)}) = {_real(d)} * {_real(ratios[k])}")
        n = len(x) - len(p.drivers)
        for i, (k, row) in enumerate(p.drivers.items()):
            t = Q(model["calibration"][k])
            self.number(f"|{_real(t)}| ≤ 1")
            self.number(f"{_real(x[n + i])} = {_real(t)} * ({lin(row, x[:n])})")

    def point(self, p, j, at, y):
        env = {k: _real(Q(v)) for k, v in at.items()}
        self.number(f"0 < {_real(Q(j))}")
        for k, f in p.functions.items():
            v = Q(y[k])
            self.number(f"2 / {_real(Q(j))} * {expr(f, env)} = {_real(v)}")
            if k in p.observations:
                r = p.table.observations[k].band
                lo, hi = Q(r.lo), Q(r.hi)
                if lo <= v <= hi:
                    self.number(f"{_real(lo)} ≤ {_real(v)} ∧ {_real(v)} ≤ {_real(hi)}")
                else:
                    self.number(f"{_real(v)} < {_real(lo)} ∨ {_real(hi)} < {_real(v)}")


def certificate(report):
    proof = Proof()
    orbit.audit(report, proof=proof)
    if not proof.claims:
        raise ValueError("Нет найденных преобразований или численных границ для сертификата Lean")
    names = LEMMAS + (BAND_LEMMAS if "intervals" in report else ())
    if "release" in report:
        names += RELEASE_LEMMAS
    return (
        "-- Polynomial identities, observation bounds and common-source reconstructions.\n"
        "-- Differentiation, kernel completeness, compilation and plan enumeration are external.\n"
        "import PhysicsCAS.Orbit\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in names)
    )
