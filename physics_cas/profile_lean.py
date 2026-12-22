"""Rebuild active cuts as Lean deductions from observations of a real function."""

from fractions import Fraction as Q

from .profile_fit import Task, plus
from .profile_hull import mix
from .profile_sources import compile_data
from .relation_lean import RelationProof
from .synthesis_lean import _linear, _real

LEMMAS = tuple("Profile." + n for n in ("box", "order", "chord", "ray", "radial", "mass", "nfw"))


def affine(endpoint):
    a, v = endpoint
    return f"({_real(a)} + {_linear(v)})"


def bound(task, item):
    cert = item["proof"]
    task.validate(cert)
    valid = "point" in cert
    target = task.goal if valid else task.zero
    v = task.zero
    total = Q(0)
    hypotheses = {}
    steps = []
    terms = []
    uses_field = False

    def assume(fact):
        return hypotheses.setdefault(fact, "h" + str(len(hypotheses)))

    def add(w, fact):
        terms.append(f"{_real(w)} * {assume(fact)}")

    def derive(w, expr, checks):
        key = "c" + str(len(steps))
        steps.append(f"have {key} := {expr}" + " (by norm_num)" * checks)
        terms.append(f"{_real(w)} * {key}")

    for code, price in cert["dual" if valid else "conflict"]:
        row, rhs = task.facet(tuple(code))
        w = Q(price)
        v = plus(v, row, w)
        total += rhs * w
        kind, i, *indices = code
        if kind in ("cap", "bound"):
            add(w, f"{_linear(row)} ≤ {_real(rhs)}")
            continue
        if kind == "span":
            add(w, f"{affine(task.lower[i])} ≤ {affine(task.upper[i])}")
            continue
        uses_field = True
        if kind == "zero":
            add(w, f"{affine(task.lower[i])} ≤ f {_real(task.right[i])}")
            h = assume("(∀ x : ℝ, f x = 0)")
            terms.append(f"{_real(w)} * ({h} {_real(task.right[i])})")
            continue
        y = task.left[i]
        j = indices[0]
        x = task.right[j] if j != -1 else Q(0)
        add(w, f"f {_real(y)} ≤ {affine(task.upper[i])}")
        if kind == "ray":
            t = y / x
            h = assume("(∃ m : ℝ, ∀ x : ℝ, f x = m*x)")
            derive(w, f"Profile.ray {h} {_real(x)} {_real(y)} {_real(t)}", 1)
        elif len(indices) == 1:
            t = Q(1)
            h = assume("MonotoneOn f (Set.Ici 0)")
            derive(w, f"Profile.order {h} {_real(x)} {_real(y)}", 2)
        else:
            k = indices[1]
            z = task.right[k]
            t = mix(x, z, y)
            h = assume("ConcaveOn ℝ (Set.Ici 0) f")
            args = " ".join(map(_real, (x, y, z, t, 1 - t)))
            derive(w, f"Profile.chord {h} {args}", 6)
            add(w * (1 - t), f"{affine(task.lower[k])} ≤ f {_real(z)}")
        add(w * t, "0 ≤ f (0 : ℝ)" if j == -1 else f"{affine(task.lower[j])} ≤ f {_real(x)}")
    for i, (a, b) in enumerate(zip(v, target, strict=True)):
        if a > b:
            add(a - b, f"0 ≤ z{i}")
    variables = " ".join(f"z{i}" for i in range(task.n))
    binder = "∀ (f : ℝ → ℝ) " if uses_field else "∀ "
    statement = (
        binder
        + f"({variables} : ℝ), "
        + " →\n  ".join([*hypotheses, f"{_linear(target)} ≤ {_real(total)}"])
    )
    intro = (
        "intro " + ("f " if uses_field else "") + variables + " " + " ".join(hypotheses.values())
    )
    tactic = "\n  ".join([intro, *steps, "linear_combination " + " + ".join(terms)])
    return statement, tactic, total


def certificate(report):
    p, _ = compile_data(report["input"], report)
    proof = RelationProof()
    seen = set()

    def emit(task, item):
        statement, tactic, total = bound(task, item)
        if statement not in seen:
            proof.claim(statement, tactic)
            seen.add(statement)
            if item["value"] is None:
                proof.claim(f"{_real(total)} < 0", "norm_num")
        if item["value"] is not None and task.floor:
            value = Q(item["value"])
            proof.claim(
                f"{_real(task.floor)} + {_real(task.goal[-1] * total)} = {_real(value)}", "norm_num"
            )

    for shape in p.shapes:
        m = report["models"][str(shape)]
        emit(Task(p, shape, p.data), m["train"])
        if m["active"]:
            for r, pred in zip(p.tests, m["predictions"], strict=True):
                for sign, item in zip((-1, 1), pred["limits"], strict=True):
                    if item is not None:
                        emit(Task(p, shape, p.data, r, sign), item)
        if m["joint"]:
            emit(Task(p, shape, p.data + tuple(r for r in p.tests if r.y is not None)), m["joint"])
    return (
        "-- Bounds for arbitrary real profiles satisfying the listed observations.\n"
        "-- Python checks compilation, profile witnesses and local projections.\n"
        "import PhysicsCAS.Profile\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
