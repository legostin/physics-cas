"""Compile sparse exclusions. For sectors and monotonicity keep the actual observations."""

from fractions import Fraction as Q

from .index_models import check, read
from .synthesis_lean import Proof, _linear, _real

LEMMAS = (
    "IndexLaw.trinomials",
    "IndexLaw.ratio",
    "IndexLaw.cancelGain",
    "IndexLaw.orderedInputs",
    "IndexLaw.transport",
    "IndexLaw.offsets",
    "IndexLaw.bendPositive",
    "IndexLaw.bendSector",
)


def exclusion(proof, p, model, rows, core):
    shape = model["shape"]
    direct = shape in ("transition", "monotone")
    active = [i for i, k in enumerate(p.features) if k in model["support"]]
    values = {r.name: r for r in rows}
    selected = (
        sorted({n.lstrip("@") for c in core if c["source"][0] == "pair" for n in c["source"][1:]})
        if direct
        else []
    )
    groups = sorted({values[n].group for n in selected})
    zs = [f"z{i}" for i in range(len(active))]
    variables = zs.copy()
    hypotheses = {}
    steps = []

    def lin(row):
        return _linear([row[i] for i in active])

    for i, z in enumerate(zs):
        hypotheses["w" + str(i)] = "0 ≤ " + z
    for j, g in enumerate(groups):
        variables.append(f"g{j}")
        if p.calibration:
            l, h = p.calibration[g]
            hypotheses[f"glo{j}"] = f"{_real(l)} ≤ g{j}"
            hypotheses[f"ghi{j}"] = f"g{j} ≤ {_real(h)}"
        else:
            hypotheses[f"gp{j}"] = f"0 < g{j}"
    for i, n in enumerate(selected):
        r = values[n]
        g = groups.index(r.group)
        variables.extend((f"x{i}", f"y{i}"))
        hypotheses.update(
            {
                f"xp{i}": f"0 < x{i}",
                f"yp{i}": f"0 < y{i}",
                f"lx{i}": f"{lin(r.left)} ≤ x{i}",
                f"ux{i}": f"x{i} ≤ {lin(r.right)}",
                f"ly{i}": f"g{g}*{_real(r.lo)} ≤ y{i}",
                f"uy{i}": f"y{i} ≤ g{g}*{_real(r.hi)}",
            }
        )
    terms = []
    total = [Q(0)] * len(active)
    for k, c in enumerate(core):
        price = Q(c["price"])
        v = list(map(Q, c["row"]))
        for i, j in enumerate(active):
            total[i] += price * v[j]
        terms.append(f"{_real(price)} * cut{k}")
        kind, *labels = c["source"]
        sign = "<" if c["strict"] else "≤"
        goal = f"0 {sign} {lin(v)}"
        if kind != "pair" or not direct:
            hypotheses[f"cut{k}"] = goal
            continue
        n, m = (x.lstrip("@") for x in labels)
        i, j = selected.index(n), selected.index(m)
        a, b = values[n], values[m]
        l, h = a.lo, b.hi
        low, high = f"ly{i}", f"uy{j}"
        if a.group != b.group:
            gi, gj = groups.index(a.group), groups.index(b.group)
            l *= p.calibration[a.group][0]
            h *= p.calibration[b.group][1]
            steps.extend(
                [
                    f"have low{k} : 1*{_real(l)} ≤ y{i} := by linarith only [ly{i}, glo{gi}]",
                    f"have high{k} : y{j} ≤ 1*{_real(h)} := by linarith only [uy{j}, ghi{gj}]",
                ]
            )
            low, high = f"low{k}", f"high{k}"
        steps.append(
            f"have q{k} := IndexLaw.cancelGain (l := {_real(l)}) (h := {_real(h)}) (by norm_num) (by norm_num) {low} {high}"
        )
        if shape == "transition":
            hypotheses[f"law{k}"] = f"IndexLaw.Sector x{i} x{j} y{i} y{j}"
            steps.append(
                f"have e{k} := IndexLaw.ratio xp{j} yp{j} (by norm_num : 0 < {_real(l)}/{_real(h)}) q{k} law{k}"
            )
            steps.append(f"norm_num [min_def] at e{k}")
        else:
            hypotheses[f"law{k}"] = f"(x{i} ≤ x{j} → y{i} ≤ y{j})"
            steps.append(
                f"have e{k} := IndexLaw.orderedInputs (by linarith only [q{k}, yp{j}] : y{j} < y{i}) law{k}"
            )
        steps.append(f"have cut{k} : {goal} := by linarith only [e{k}, ux{i}, lx{j}]")
    check(all(t <= 0 for t in total))
    terms.extend(f"{_real(-t)} * w{i}" for i, t in enumerate(total) if t)
    goal = (
        "∀ "
        + " ".join(variables)
        + " : ℝ,\n    "
        + " →\n    ".join(hypotheses.values())
        + " → False"
    )
    steps.insert(0, "intro " + " ".join(variables + list(hypotheses)))
    steps.append("have impossible : (0:ℝ) < 0 := by\n    linear_combination " + " + ".join(terms))
    steps.append("exact (lt_irrefl _ impossible)")
    proof.claim(goal, "\n  ".join(steps))


def bend(proof, p, model, rows, point):
    """Closed inequalities for the explicit squared response on each source interval."""
    a, b = map(Q, point["coefficients"])
    weights = [Q(point["weights"][k]) for k in p.features]
    gains = {k: Q(v) for k, v in point["gains_squared"].items()}
    guards = [f"0 < {_real(a)}", f"0 < {_real(b)}"]
    for k, w in zip(p.features, weights, strict=True):
        guards.append(f"0 ≤ {_real(w)}")
        if k not in model["support"]:
            guards.append(f"{_real(w)} = 0")
        elif k in p.bounds:
            l, h = p.bounds[k]
            guards.extend(
                [
                    f"0 < {_real(weights[0])}",
                    f"{_real(l)}*{_real(weights[0])} ≤ {_real(w)}",
                    f"{_real(w)} ≤ {_real(h)}*{_real(weights[0])}",
                ]
            )
    for g, (l, h) in p.calibration.items():
        guards.extend([f"{_real(l)}^2 ≤ {_real(gains[g])}", f"{_real(gains[g])} ≤ {_real(h)}^2"])
    proof.claim(" ∧\n    ".join(guards), "norm_num")

    def lin(v):
        return (
            "("
            + " + ".join(
                f"{_real(x)}*{_real(w)}" for x, w in zip(v, weights, strict=True) if x and w
            )
            + ")"
        )

    for row in rows:
        g = _real(gains.get(row.group, Q(1)))
        l, h = lin(row.left), lin(row.right)
        proof.claim(
            f"0 < {l} ∧\n    {g}*{_real(row.lo)}^2 ≤ IndexLaw.bend {_real(a)} {_real(b)} {h} ∧\n    IndexLaw.bend {_real(a)} {_real(b)} {l} ≤ {g}*{_real(row.hi)}^2",
            "norm_num [IndexLaw.bend, min_def]",
        )


def finish(proof):
    check(proof.claims, "Нет прямого исключения или явной формулы transition для Lean")
    return (
        "-- Direct exclusions and compact transition witnesses. Selection, input conversion, coverage and\n"
        "-- inference from the original data are external.\nimport PhysicsCAS.Index\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )


def append(proof, r):
    p = read(r["input"])
    for model in r["models"].values():
        for phase, rows in [("training", p.train), ("joint", p.train + p.opened)]:
            fit = model.get(phase, {})
            if "conflict" in fit:
                exclusion(proof, p, model, rows, fit["conflict"])
            point = model.get(phase + "_formula")
            if point and model["shape"] == "transition":
                bend(proof, p, model, rows, point)
            trial = model.get(phase + "_minimum", {}).get("obstruction", {})
            if "conflict" in trial:
                exclusion(proof, p, model, rows, trial["conflict"])


def certificate(r):
    proof = Proof()
    append(proof, r)
    return finish(proof)
