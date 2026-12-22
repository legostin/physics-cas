"""Derive the two source laws directly from the covariant engine."""

from dataclasses import replace

import sympy as sp

from . import curved_lean, jet_identities
from .curvature import Coupled, phi
from .geometry import Metric
from .tube_models import Y, check, density


def derive():
    t, y, z, p = sp.symbols("t y z p")
    scale, e, m, X = sp.symbols("l e m X")
    f, h, a, k = (sp.Function(name)(y) for name in ("f", "h", "A", "k"))
    u = f / (1 - y)
    g = sp.diag(-(u**2), u**2 / (4 * scale * y * (1 - y) ** 3), u**2, y / ((1 - y) * scale * u**2))
    seed = Coupled(
        Metric((t, y, z, p), g), (0, 0, e * t, a), y, 1, k.subs(y, phi), h.subs(y, phi), 0
    )

    # sqrt(-g) H F^yp = m. Integrate Maxwell once on the open chart.
    volume = u**2 / (2 * scale * (1 - y) ** 2)
    check(sp.cancel(volume**2 + g.det()) == 0)
    induction = sp.cancel(volume * h * seed.raised[1, 3])
    ap = sp.solve(induction - m, a.diff(y))[0]
    substitutions = {a.diff(y): ap, a.diff(y, 2): ap.diff(y)}

    def apply(term):
        return sp.cancel(term.xreplace(substitutions))

    # Use X for the total source, so e² = (X - m²/H)/H. Solve
    # two independent Einstein equations with no guess for K or X.
    seed_eq = seed.metric_equation
    rows = [apply(seed_eq[i, i]).subs(e**2, (X - m**2 / h) / h) for i in (0, 3)]
    values = sp.solve(rows, (k, X), dict=True)
    check(len(values) == 1)
    kinetic = sp.factor(values[0][k])
    strength = sp.expand(values[0][X])
    check(
        Y == y
        and kinetic == -2 * f.diff(y, 2) / f
        and sp.expand(strength - 8 * scale * density(f)) == 0
    )
    system = replace(seed, kinetic=kinetic.subs(y, phi))
    residual = m**2 / h + e**2 * h - strength
    weight = (1 - y) ** 4 / (2 * f**4)
    signs = {"metric(t,t)": 1, "metric(y,y)": -1, "metric(z,z)": 1, "metric(p,p)": -1}

    # Each row is an equality for arbitrary f and h. Do not impose the
    # source relation or its derivative as simplification rules.
    proof_rows = [("induction", (apply(induction), -m))]
    for label, terms in curved_lean.parts(system):
        target = weight * (
            residual.diff(y) if label == "scalar" else signs.get(label, 0) * residual
        )
        proof_rows.append((label, (*map(apply, terms), -target)))
    # The original pair also fixes K uniquely on 0<y<1.
    proof_rows.append(
        (
            "isolate K",
            (
                *(apply(v[i, i]) for i in (0, 3) for v in seed.metric_terms),
                -4 * scale * y * (1 - y) ** 5 * (k - kinetic) / f**2,
            ),
        )
    )
    checks = jet_identities.compile_rows(proof_rows, y, {f: 3, h: 1, k: 0})
    result = {
        "kinetic": str(kinetic),
        "source": str(strength),
        "potential_derivative": str(ap),
        "factor": str(weight),
        "metric": signs,
        "scalar": "source residual derivative",
        "components": len(proof_rows) - 2,
        "identities": {
            c.label: {"denominator": str(c.denominator), "terms": list(map(str, c.numerators))}
            for c in checks
        },
    }
    return result, curved_lean.identities(checks)
