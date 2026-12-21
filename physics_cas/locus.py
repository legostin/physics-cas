"""Parameter loci for rational chart identities with explicit nonzero guards."""

from dataclasses import dataclass

import sympy as sp


def coefficients(expr, coordinates):
    return sp.Poly(expr, *coordinates, domain="EX").coeffs()


def obligations(components, coordinates):
    """Only numerators are compared. Original chart denominators remain guards."""
    rows = {}
    for label, value in components.items():
        if value != 0:
            num = sp.cancel(value).as_numer_denom()[0]
            rows[label] = tuple(coefficients(num, coordinates))
    return rows


def normalized(equations, params, units):
    # Strip only products of parameters explicitly required to be nonzero.
    unique = set()
    for eq in equations:
        if not eq:
            continue
        poly = sp.Poly(eq, *params, domain=sp.QQ)
        if poly.is_zero:
            continue
        powers, _ = poly.terms_gcd()
        common = sp.prod(y**n for y, n in zip(params, powers) if y in units)
        unique.add(sp.expand(poly.monic().as_expr() / common))
    return sorted(unique, key=lambda e: (sp.count_ops(e), str(e)))


def pivot(rows, variables):
    for row in rows:
        for x in variables:
            if x in row.free_symbols:
                c = row.diff(x)
                if c.is_Rational and c != 0:
                    return x, -row.xreplace({x: sp.S.Zero}) / c
    return None


@dataclass(frozen=True)
class Locus:
    substitutions: dict
    relations: tuple
    variables: tuple
    initial_count: int
    reduced_count: int

    @property
    def inconsistent(self):
        return self.relations == (sp.S.One,)

    def divide(self, polynomial, axes=()):
        """Return explicit polynomial multipliers of the final relations and a remainder."""
        if not self.relations:
            return (), sp.expand(polynomial)
        # SymPy returns no quotients for a zero dividend. Preserve one
        # multiplier per relation even for components vanishing identically.
        if sp.expand(polynomial) == 0:
            return (sp.S.Zero,) * len(self.relations), sp.S.Zero
        quotients, remainder = sp.reduced(
            polynomial, self.relations, *self.variables, *axes, domain=sp.QQ, order="lex"
        )
        return tuple(quotients), remainder


def solve(rows, coordinates, unknowns, parameters, guards):
    """Solve over Q, preserving exceptional parameter values and algebraic branches.

    Parameters outside unknowns are eliminated last, never assumed invertible.
    Only unconditional polynomial substitutions are made. Nonzero conditions
    are imposed by adjoining an inverse before lexicographic elimination.
    """
    ordered = unknowns + tuple(x for x in parameters if x not in unknowns)
    polys = [f for terms in rows.values() for f in terms]
    size = len(polys)
    steps = {}
    units = set(guards)
    while True:
        polys = normalized(polys, ordered, units)
        pair = pivot(polys, unknowns)
        if not pair:
            break
        x, v = pair
        steps[x] = v
        polys = [p.xreplace({x: v}) for p in polys]
    remaining = tuple(x for x in ordered if x not in steps)
    # Resolve the substitutions in reverse order before evaluating guards.
    subst = {}
    for x, v in reversed(steps.items()):
        subst[x] = sp.expand(v.xreplace(subst))
    # A nonzero numerical coefficient guarantees a nonempty open chart for
    # that guard. Other guards must be simultaneously realizable at some point.
    required = []
    for g in guards:
        value = sp.expand(g.xreplace(subst))
        if not any(c.is_Rational and c != 0 for c in coefficients(value, coordinates)):
            required.append(value)
    domain = sp.sympify(sp.prod(required))
    eliminate = tuple(x for x in coordinates if domain.has(x))
    if domain != 1:
        aux = sp.Dummy("inverse")
        eliminate = (aux, *eliminate)
        polys.append(aux * domain - 1)
    if polys and not (eliminate or remaining):
        # After the last pivot the only possible obstruction is a constant.
        constraints = [sp.S.One]
    elif polys:
        basis = sp.groebner(polys, *eliminate, *remaining, domain=sp.QQ, order="lex")
        constraints = [v for v in basis if not v.has(*eliminate)]
    else:
        constraints = []
    if constraints == [1]:
        return Locus({}, (sp.S.One,), ordered, size, len(polys))
    # Read off exact polynomial assignments where possible. A quadratic
    # condition is kept as an equality; picking one sign would lose solutions.
    while pair := pivot(constraints, unknowns):
        x, v = pair
        subst[x] = v
        remaining = tuple(y for y in remaining if y != x)
        subst = {key: sp.expand(value.xreplace({x: v})) for key, value in subst.items()}
        constraints = [sp.expand(e.xreplace({x: v})) for e in constraints]
        constraints = [e for e in constraints if e != 0]
    if constraints:
        basis = sp.groebner(constraints, *remaining, domain=sp.QQ, order="lex")
        subst = {x: basis.reduce(v)[1] for x, v in subst.items()}
        constraints = [p.clear_denoms()[1].as_expr() for p in basis.polys]
    result = Locus(subst, tuple(constraints), remaining, size, len(polys))
    for terms in rows.values():
        for eq in terms:
            if result.divide(eq.xreplace(subst))[1] != 0:
                raise ArithmeticError("Остаток исходного полинома не обращается в ноль")
    return result
