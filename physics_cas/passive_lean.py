"""Lean certificates for passive order bounds and candidate exclusions."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .passive_lift import expand
from .passive_models import check, read
from .passive_rank import windows
from .passive_system import data
from .passive_wave import run
from .relation_lean import RelationProof
from .synthesis_lean import _linear, _real

LEMMAS = tuple(
    "Passive." + name
    for name in (
        "recurrence",
        "shift",
        "dependence",
        "residual",
        "cover",
        "floor",
        "lift",
        "transport",
    )
)


def triple(proof, p, item):
    rows = windows(p, item["shifts"])
    lower = Q(item["lower"])
    duals = [lp.unpack(part["dual"], len(rows)) for part in item["signs"]]
    used = sorted(set().union(*duals))
    norm = "(|z0| + |z1| + |z2|)"
    _, k, m = item["shifts"]
    idx = {c: j for j, c in enumerate(p.channels)}
    points = sorted({(idx[rows[i][0]], rows[i][1] + s) for i in used for s in (0, k, m)})
    channels = sorted({j for j, _ in points})
    ys = " ".join(f"y{j}" for j in channels)
    conditions = [f"Passive.Follows a b y{j}" for j in channels]
    conditions.extend(f"|{_real(p.series[p.channels[j]][t])} - y{j} {t}| ≤ e" for j, t in points)
    prefix = f"∀ (a b e : ℝ) ({ys} : ℕ → ℝ), 0 ≤ e →\n  "
    goal = prefix + " →\n  ".join([*conditions, f"{_real(lower)} ≤ e"])
    names = " ".join([*(f"f{j}" for j in channels), *(f"d{j}_{t}" for j, t in points)])
    steps = [
        f"intro a b e {ys} he {names}",
        f"obtain ⟨z0,z1,z2,hn,h⟩ := Passive.dependence a b {k} {m}",
        f"have hee : 0 ≤ e * {norm} := mul_nonneg he hn.le",
    ]
    for i in used:
        c, t, row = rows[i]
        j = idx[c]
        steps.append(
            f"have h{i} : |{_linear(row)}| ≤ e * {norm} := by\n"
            f"    have u := Passive.residual (h y{j} f{j} {t}) d{j}_{t} d{j}_{t + k} d{j}_{t + m}\n"
            "    convert u using 2; ring_nf"
        )
    steps += ["apply Passive.floor hn", "apply Passive.cover"]
    for w in duals:
        slack = 1 - sum(map(abs, w.values())) * lower
        check(slack >= 0)
        steps.append(
            f"· rw [← abs_of_nonneg (show 0 ≤ {_real(lower)} by norm_num), ← abs_mul]\n    apply abs_le.mpr\n    constructor"
        )
        for orientation in (-1, 1):
            terms = []
            for i, val in sorted(w.items()):
                j = 2 if orientation * val > 0 else 1
                terms.append(f"{_real(lower * abs(val))} * (abs_le.mp h{i}).{j}")
            if slack:
                terms.append(f"{_real(slack)} * hee")
            steps.append("  · linear_combination " + " + ".join(terms))
    proof.claim(goal, "\n  ".join(steps))


def order(proof, p, item):
    if not item.get("signs"):
        return
    if len(item["shifts"]) == 3:
        triple(proof, p, item)
        return
    rows = windows(p, item["shifts"])
    for part in item["signs"]:
        w = lp.unpack(part["dual"], len(rows))
        faces = []
        prices = []
        for i, v in w.items():
            faces.append((tuple(x if v > 0 else -x for x in rows[i][-1]), Q(1)))
            prices.append(abs(v))
        proof.bound(faces, part["sign"], Q(part["radius"]), prices)


def verify_wave(proof, p, item):
    params = tuple(map(Q, item["parameters"]))
    a, b = map(_real, params[:2])
    proof.claim(f"0 < {b} ∧ {b} < 1 ∧ {a}^2 < 4*{b}", "norm_num")
    for j, c in enumerate(p.channels):
        values = [(t, v) for t, v in enumerate(p.series[c])]
        values.extend((t, v) for _, key, t, v in p.tests if key == c and v is not None)
        ys = run(params, j, max(t for t, _ in values) + 1)[0]
        for i, y in enumerate(ys[2:], 2):
            proof.claim(
                f"{_real(y)} = {a} * {_real(ys[i - 1])} - {b} * {_real(ys[i - 2])}", "norm_num"
            )
        for i, v in values:
            bound = Q(item["upper"]) if i < len(p.series[c]) else abs(ys[i] - v)
            proof.claim(f"|{_real(ys[i])} - {_real(v)}| ≤ {_real(bound)}", "norm_num [abs_le]")


def model_bounds(proof, p, m, item):
    for phase in ("training", "joint"):
        if phase not in item:
            continue
        rows = data(p, m, [] if phase == "training" else p.tests)
        fit = item[phase]["fit"]
        if "conflict" in fit:
            w = lp.unpack(fit["conflict"], len(rows))
            faces = []
            for i, v in w.items():
                r = rows[i]
                s = -1 if v > 0 else 1
                faces.append((tuple(s * x for x in r.row), r.width + s * r.residual))
            z, t = lp.interval(rows, w)
            proof.bound(faces, [0] * len(m.ids), t - z, list(map(abs, w.values())))
            proof.claim(f"{_real(t - z)} < 0", "norm_num")
        elif phase == "training":
            # The nominal feasible point also satisfies the padded outer problem.
            witness = item[phase].get("nominal", {}).get("fit", fit)
            if "point" in witness:
                x = list(map(Q, witness["point"]))
                for i, r in enumerate(rows):
                    width = p.error if i < len(rows) - len(m.ids) else r.width
                    expr = (
                        " + ".join(
                            f"{_real(a)} * {_real(b)}" for a, b in zip(r.row, x, strict=True) if a
                        )
                        or "(0 : ℝ)"
                    )
                    proof.claim(f"|({expr}) - {_real(r.y)}| ≤ {_real(width)}", "norm_num [abs_le]")


def certificate(report):
    proof = RelationProof()
    _, p = expand(report["input"], read(report["input"]))
    rank = report["rank"]
    for k in rank["best"].values():
        order(proof, p, rank["trials"][k])
    if report["wave"]:
        verify_wave(proof, p, report["wave"])
    for model in p.models:
        model_bounds(proof, p, model, report["models"][model.name])
    return (
        "-- Passive sample inequalities. Matrix assembly and time indexing are external.\n"
        "import PhysicsCAS.Passive\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
