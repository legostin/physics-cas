"""Lower polynomial expressions to a typed Lean AST and check a fresh theorem."""

import re
import subprocess
import tempfile
from functools import reduce
from pathlib import Path

import sympy as sp

from .discover import raw_residual
from .model import (
    LENGTH,
    MASS,
    RADIUS_CONSTRAINT,
    VELOCITY,
    Dimension,
    Model,
    axes,
    m,
    rho,
    v,
)

ROOT = Path(__file__).resolve().parents[1]
THEOREM = "Generated.conservation"
POISSON_THEOREM = "Generated.poissonRelations"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def dimension(dim: Dimension, *, compact=False) -> str:
    factors = []
    for base, n in (("M𝓭", dim.mass), ("L𝓭", dim.length), ("T𝓭", dim.time)):
        factors += [base if n > 0 else base + "⁻¹"] * abs(n)
    if compact and len(factors) > 1:
        return f"ofLTMCTDimensionBase ({dim.length}) ({dim.time}) ({dim.mass}) 0 0"
    return " * ".join(factors) or "1"


def expression(expr: sp.Expr, model: Model) -> str:
    """Render closed syntax only. Signals carry their own derivative proof."""
    dims = {m: MASS} | model.parameters | model.state
    # Long planar sums benefit from intermediate dimension checks. On the
    # line, leave Lean the simple product type (including the quintic model).
    compact = len(model.state) > 2 and sp.Poly(expr, *dims).total_degree() >= 6
    refs = (
        {m: "(param M𝓭 m)"}
        | {
            p: f"(param ({dimension(d, compact=compact)}) p_{p})"
            for p, d in model.parameters.items()
        }
        | {s: str(s) for s in model.state}
    )
    terms = []
    for powers, coeff in sp.Poly(expr, *dims, domain=sp.QQ).terms():
        factors = [s for s, power in zip(dims, powers) for _ in range(power)]
        if not factors:
            raise ValueError("Безразмерный член в физическом выражении.")
        product = refs[factors[0]]
        dim = dims[factors[0]]
        for s in factors[1:]:
            product = f"(times {product} {refs[s]})"
            if compact:
                dim *= dims[s]
                product = f"(typed ({dimension(dim, compact=True)}) {product})"
        terms.append(product if coeff == 1 else f"(scale ({coeff}) {product})")
    return reduce(lambda a, b: f"(plus {a}\n    {b})", terms)


def _state_binders(model: Model, expr: sp.Expr | None = None) -> str:
    names = {LENGTH: "L𝓭", VELOCITY: "velocityDim", LENGTH**-1: "L𝓭⁻¹"}
    return " ".join(
        f"({symbol if expr is None or expr.has(symbol) else '_' + str(symbol)} : Signal I "
        f"{names[dim]})"
        for symbol, dim in model.state.items()
    )


def _parameters(symbols, expr=None) -> str:
    names = []
    for symbol in symbols:
        name = "m" if symbol == m else f"p_{symbol}"
        names.append(name if expr is None or expr.has(symbol) else "_" + name)
    return " ".join(names)


def _motion(model: Model, used: set[sp.Symbol]):
    """Build both component definitions and the equations that use them."""
    definitions, hypotheses, forces = [], [], {}
    variables = " ".join(map(str, model.state))
    # Force evaluation is pointwise. No time derivative of the force is needed.
    params = " ".join(f"p_{p}" if p in used else f"(p_{p} u)" for p in model.parameters)
    for q, u, f in axes(model.force):
        name = "force" if u == v else f"force{str(q).upper()}"
        binders = f"({_parameters(model.parameters, f)} : ℝ) " if params else ""
        body = expression(f, model) if f != 0 else "param forceDim 0"
        forces[u] = (name, body, f)
        definitions.append(f"""def {name} {binders}{_state_binders(model, f)} :
    Signal I forceDim :=
  {body}""")
        call = " ".join(filter(None, (name, params, variables)))
        xy = f"h{q}" if q in used or rho in used else f"_h{q}"
        vel = f"h{u}" if u in used else f"_h{u}"
        hypotheses.extend(
            (
                f"({xy} : ∀ u ∈ I, {q}.rate u = {u}.value u)",
                f"({vel} : ∀ u ∈ I, {u}.rate u = ({call}).value u / m)",
            )
        )
    if model.inverse_radius:
        hypotheses.extend(
            (
                "(_positive : ∀ u ∈ I, 0 < rho.value u)",
                "(hr : ∀ u ∈ I, rho.value u ^ 2 * (x.value u ^ 2 + y.value u ^ 2) = 1)",
            )
        )
    return definitions, hypotheses, forces


def _constraint_multiplier(model, expr, used):
    """Render the quotient as a certificate. Lean checks the resulting equality."""
    quotient, _ = sp.div(raw_residual(model.force, expr), RADIUS_CONSTRAINT, *model.state)
    if not quotient:
        return None
    refs = {m: "m"} | {p: f"p_{p}" if p in used else f"(p_{p} u)" for p in model.parameters}
    refs.update({s: f"({s}.value u)" for s in model.state})
    terms = []
    for powers, coeff in sp.Poly(quotient, *refs, domain=sp.QQ).terms():
        factors = [s for s, n in zip(refs.values(), powers) for _ in range(n)]
        terms.append(" * ".join([f"({coeff})", *factors]))
    return " + ".join(terms)


def _direct_proof(model, expr, name, call, body, forces, used):
    # Substitute only the derivatives present in this polynomial. In particular,
    # a conserved component need not depend on the force along the other axis.
    active = {u: item for u, item in forces.items() if expr.has(u)}
    rules = [name, *(fname for fname, _, _ in active.values()), "param"]
    rules += [f"h{u} u hu" for u in active]
    if expr.has(rho):
        rules.append("inverseRadiusRate x y rho ho hr hu")
    rules += [f"h{q} u hu" for q, _, _ in axes(model.force) if expr.has(q, rho)]
    sources = [body, *(text for _, text, _ in active.values())]
    for op in ("typed", "times", "plus", "scale"):
        if any(f"({op} " in source for source in sources):
            rules.append(op)
    if any(f == 0 for _, _, f in active.values()):
        rules.append("zero_div")
    proof = f"""by
    refine {call}.conserved ho hc ?_ hs ht
    intro u hu
    simp only [{", ".join(rules)}]"""
    multiplier = _constraint_multiplier(model, expr, used) if model.inverse_radius else None
    if multiplier:
        proof += f"\n    linear_combination (norm := (field_simp <;> ring)) (({multiplier}) / m) * hr u hu"
    elif any(f != 0 for _, _, f in active.values()):
        proof += "\n    field_simp\n    ring"
    elif not expr.is_Symbol:
        proof += "\n    all_goals ring"
    return proof


def generate(model: Model, invariants: tuple[sp.Expr, ...] | sp.Expr) -> str:
    """One theorem asserts conservation of every displayed basis element."""
    if isinstance(invariants, sp.Expr):
        invariants = (invariants,)
    if not invariants:
        raise ValueError("Нет инвариантов для проверки.")
    used = set().union(*(expr.free_symbols for expr in invariants))
    definitions, hypotheses, forces = _motion(model, used)
    # A coefficient absent from every integral can vary freely along a solution.
    # This generalization takes place only after discovery, and Lean rechecks it.
    parameters = (m, *(p for p in model.parameters if p in used))
    varying = [p for p in model.parameters if p not in used]
    args = _parameters(parameters)
    theorem_args = f"({args} : ℝ)"
    assumptions = "All coefficients are constant in time."
    if varying:
        theorem_args += f" ({_parameters(varying)} : ℝ → ℝ)"
        assumptions = "Coefficients absent from the integrals may vary with time."
    inputs = f"{args} " + " ".join(map(str, model.state))
    claims, steps = [], []
    for i, expr in enumerate(invariants, start=1):
        name = f"integral{i}"
        call = f"({name} {inputs})"
        dim = model.dimension_of(expr)
        claim = f"{call}.value s = {call}.value t"
        claims.append(claim)
        product = i > 1 and expr == invariants[i - 2] * invariants[0]
        if product:
            # Signal.times inherits its dimension and proof from the lower powers.
            result_type = ""
            body = f"times (integral{i - 1} {inputs}) (integral1 {inputs})"
            proof = f"congrArg₂ (fun a b : ℝ => a * b) h{i - 1} h1"
        else:
            body = expression(expr, model)
            dim_text = dimension(dim, compact="(typed " in body)
            result_type = f" :\n    Signal I ({dim_text})"
            proof = _direct_proof(model, expr, name, call, body, forces, used)
        used_in_def = None if product else expr
        binders = _parameters(parameters, used_in_def)
        state = _state_binders(model, used_in_def)
        definitions.append(f"""def {name} ({binders} : ℝ) {state}{result_type} :=
  {body}""")
        steps.append(f"  have h{i} : {claim} := {proof}")
    conclusion = " ∧\n    ".join(claims)
    witnesses = ", ".join(f"h{i}" for i in range(1, len(claims) + 1))
    result = f"⟨{witnesses}⟩" if len(claims) > 1 else witnesses
    defs = "\n\n".join(definitions)
    equations = "\n    ".join(hypotheses)
    proof_steps = "\n".join(steps)
    hm = "hm" if any(u in used and f != 0 for _, u, f in axes(model.force)) else "_hm"
    # Quartic planar sums can exceed Lean's default budget while reducing
    # products of Physlib dimensions. Keep a finite limit local to this namespace.
    budget = ""
    if model.inverse_radius or (len(model.state) > 2 and model.degree >= 4):
        budget = "set_option maxHeartbeats 2000000\n"
    return f"""-- Generated by physics_cas. {assumptions}
import PhysicsCAS

open PhysicsCAS PhysicsCAS.Signal Dimension
noncomputable section
namespace Generated
{budget}variable {{I : Set ℝ}}

{defs}

theorem conservation {theorem_args} ({hm} : 0 < m)
    (ho : IsOpen I) (hc : IsPreconnected I)
    {_state_binders(model)}
    {equations}
    {{s t : ℝ}} (hs : s ∈ I) (ht : t ∈ I) :
    {conclusion} := by
{proof_steps}
  exact {result}

end Generated

#print axioms {THEOREM}
"""


def audit(log: str, theorem: str = THEOREM) -> list[str]:
    # Lean prints a sentence instead of an empty list for axiom-free proofs.
    head = rf"'{re.escape(theorem)}' "
    pattern = rf"^{head}(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$"
    matches = re.findall(pattern, log, re.MULTILINE)
    if len(matches) != 1 or len(re.findall(head, log)) != 1 or "sorry" in log:
        raise RuntimeError("Нет однозначного отчёта Lean об аксиомах.\n" + log)
    names = {a.strip() for a in matches[0].split(",") if a.strip()}
    if names - AXIOMS:
        raise RuntimeError("Недопустимые аксиомы: " + ", ".join(sorted(names - AXIOMS)))
    return sorted(names)


def verify(source: str, *, theorem: str = THEOREM, also: tuple[str, ...] = ()) -> list[str]:
    """Run only on generated source. External Lean files are executable code."""

    def lake(*args):
        result = subprocess.run(
            [str(ROOT / "scripts/lake"), *args],
            cwd=ROOT,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if result.returncode != 0:
            raise RuntimeError("Проверка Lean не прошла.\n" + result.stdout[-4000:])
        return result.stdout

    target = next(
        (
            name
            for name in (
                "PhysicsCAS.Continuation",
                "PhysicsCAS.Scaling",
                "PhysicsCAS.Universal",
                "PhysicsCAS.Bridge",
                "PhysicsCAS.Repair",
                "PhysicsCAS.Resolve",
                "PhysicsCAS.Profile",
                "PhysicsCAS.Transport",
                "PhysicsCAS.Feedback",
                "PhysicsCAS.Passive",
                "PhysicsCAS.Drive",
                "PhysicsCAS.Enclose",
                "PhysicsCAS.Waves",
                "PhysicsCAS.Channels",
                "PhysicsCAS.Uplift",
                "PhysicsCAS.Extend",
                "PhysicsCAS.Causality",
                "PhysicsCAS.Latent",
                "PhysicsCAS.Campaign",
                "PhysicsCAS.Revise",
                "PhysicsCAS.Coherence",
                "PhysicsCAS.Calibrate",
                "PhysicsCAS.Orbit",
                "PhysicsCAS.Levels",
                "PhysicsCAS.Origin",
                "PhysicsCAS.Mirror",
                "PhysicsCAS.Tone",
                "PhysicsCAS.Budget",
                "PhysicsCAS.Reciprocity",
                "PhysicsCAS.Anchor",
                "PhysicsCAS.Holdout",
                "PhysicsCAS.Hierarchy",
                "PhysicsCAS.Alignment",
                "PhysicsCAS.Mixing",
                "PhysicsCAS.Relay",
                "PhysicsCAS.Predict",
                "PhysicsCAS.Shield",
                "PhysicsCAS.Vacuum",
                "PhysicsCAS.Evolve",
                "PhysicsCAS.Segment",
                "PhysicsCAS.Virial",
                "PhysicsCAS.Saddle",
                "PhysicsCAS.Assay",
                "PhysicsCAS.Torus",
                "PhysicsCAS.Casimir",
                "PhysicsCAS.Radiative",
                "PhysicsCAS.Exposure",
                "PhysicsCAS.Pendulum",
                "PhysicsCAS.Drift",
                "PhysicsCAS.Phase",
                "PhysicsCAS.Poles",
                "PhysicsCAS.Sumrule",
                "PhysicsCAS.Opacity",
                "PhysicsCAS.Tension",
                "PhysicsCAS.Polygon",
                "PhysicsCAS.Hessian",
                "PhysicsCAS.Twins",
                "PhysicsCAS.Deform",
                "PhysicsCAS.Valley",
                "PhysicsCAS.Escape",
                "PhysicsCAS.Facet",
                "PhysicsCAS.Barrier",
                "PhysicsCAS.Flux",
                "PhysicsCAS.Dilation",
                "PhysicsCAS.Matching",
                "PhysicsCAS.Isotone",
                "PhysicsCAS.Rescale",
                "PhysicsCAS.Ceiling",
                "PhysicsCAS.Ratio",
                "PhysicsCAS.Tradeoff",
                "PhysicsCAS.Rosen",
                "PhysicsCAS.Pulses",
                "PhysicsCAS.Beams",
                "PhysicsCAS.Edges",
                "PhysicsCAS.Sampling",
                "PhysicsCAS.Copies",
                "PhysicsCAS.Half",
                "PhysicsCAS.GainBox",
                "PhysicsCAS.Trace",
                "PhysicsCAS.Separate",
                "PhysicsCAS.CrossBase",
                "PhysicsCAS.CrossLab",
                "PhysicsCAS.Sweep",
                "PhysicsCAS.Intensity",
                "PhysicsCAS.Amplitude",
                "PhysicsCAS.Resilient",
                "PhysicsCAS.Collision",
                "PhysicsCAS.Hidden",
                "PhysicsCAS.Polar",
                "PhysicsCAS.Atlas",
                "PhysicsCAS.Duality",
                "PhysicsCAS.Index",
                "PhysicsCAS.Implicit",
                "PhysicsCAS.Tube",
                "PhysicsCAS.Optics",
                "PhysicsCAS.Scatter",
                "PhysicsCAS.Power",
                "PhysicsCAS.Response",
                "PhysicsCAS.Relations",
                "PhysicsCAS.Probes",
                "PhysicsCAS.Structure",
                "PhysicsCAS.Portals",
                "PhysicsCAS.Transfer",
                "PhysicsCAS.Frames",
                "PhysicsCAS.Lab",
                "PhysicsCAS.Measure",
                "PhysicsCAS.Spectra",
                "PhysicsCAS.Layered",
                "PhysicsCAS.Mixtures",
            )
            if f"import {name}" in source
        ),
        "PhysicsCAS",
    )
    lake("build", target)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "Proof.lean"
        path.write_text(source, encoding="utf-8")
        log = lake("env", "lean", str(path.relative_to(ROOT)))
        axioms = set(audit(log, theorem))
        for name in also:
            axioms.update(audit(log, name))
        for extra in (
            POISSON_THEOREM,
            "Generated.variation",
            "Generated.currentConstraints",
            "Generated.sparsest",
        ):
            if f"#print axioms {extra}" in source:
                axioms.update(audit(log, extra))
        return sorted(axioms)
