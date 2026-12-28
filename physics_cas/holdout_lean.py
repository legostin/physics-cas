"""Real inequalities on the compiled ranges. No proof of source or phase reduction."""

from fractions import Fraction as Q

from . import holdout, holdout_shape
from .campaign_lean import Certificates
from .holdout_rows import Problem
from .synthesis_lean import _real

LEMMAS = tuple(
    "HoldoutLaw." + s
    for s in (
        "chord",
        "box",
        "hit",
        "miss",
        "noShift",
        "adjustment",
        "inside",
        "reciprocal",
        "projection",
        "product",
        "forbidden",
    )
)


def vals(*xs):
    return tuple(_real(Q(x)) for x in xs)


def full(proof, p, w, row, test):
    left, right = map(Q, test["native"])
    l, h, k, u, y, d = vals(left, right, p.primary, row.sigma, row.y, row.rounding)
    x = Q(test["required"][0])
    if x:
        dist = f"{l}-{y}" if left > row.y else f"{y}-{h}"
        proof.number(f"{_real(x)}*{u}+{d} = {dist}")
    if test["levels"][str(p.primary)]["status"] == "refuted":
        proof.claim(
            f"∀ x : ℝ, {l} ≤ x ∧ x ≤ {h} → |x-{y}| ≤ {k}*{u}+{d} → False",
            "intro x hx hy\n  exact HoldoutLaw.miss hx hy (by norm_num)",
        )
        # A stronger check, when possible, needs only the amplitude bound.
        if not row.inverse:
            a, b, c = vals(w.offset, w.drift, w.norm)
            start, end = vals(row.l - w.reference, row.r - w.reference)
            ys = row.gate(p.primary)
            lower = (
                min(w.drift * (row.l - w.reference), w.drift * (row.r - w.reference))
                + w.offset
                - w.norm
            )
            upper = (
                max(w.drift * (row.l - w.reference), w.drift * (row.r - w.reference))
                + w.offset
                + w.norm
            )
            if lower > ys.high or upper < ys.low:
                proof.claim(
                    f"∀ t z : ℝ, {start} ≤ t → t ≤ {end} → |z| ≤ {c} → "
                    f"|{a}+{b}*t+z-{y}| ≤ {k}*{u}+{d} → False",
                    "intro t z hl hh hz hy\n  rcases abs_le.mp hy with ⟨q,r⟩\n  rcases abs_le.mp hz with ⟨s,v⟩\n  linarith",
                )


def calibration(proof, p, rows, data):
    result = data["levels"][str(p.primary)]["calibration"]
    if result["status"] != "refuted":
        return
    i, j = result["binding"]
    r = data["rows"][i]["forward"]["outer"][1]
    l = data["rows"][j]["forward"]["outer"][0]
    u = rows[i].convert(p.scale, p.primary).low
    v = rows[j].convert(p.scale, p.primary).high
    x, y, h, k = vals(r, l, u, v)
    proof.claim(
        f"∀ x y d : ℝ, x ≤ {x} → {y} ≤ y → {h} ≤ x+d → y+d ≤ {k} → False",
        "intro x y d a b c e\n  exact HoldoutLaw.noShift a b c e (by norm_num)",
    )


def shape(proof, p, w, rows, data):
    k = p.primary
    if "levels" not in data:
        return
    r = data["levels"][str(k)]
    bands = {n: u.convert(p.scale, k) for n, u in rows.items()}
    if "uniform" in data:
        entry = data["uniform"]
        level = min(map(Q, entry["offsets"]))
        a, b = vals(*entry["offsets"][str(level)])
        proof.number(f"{a} ≤ {b}")
        for n, band in entry["shapes"].items():
            u, v = vals(*band)
            l, h = vals(*rows[n].convert(p.scale, level).record())
            proof.claim(
                f"∀ x : ℝ, {u} ≤ x ∧ x ≤ {v} → ∀ d : ℝ, {a} ≤ d → d ≤ {b} → {l} ≤ x+d ∧ x+d ≤ {h}",
                f"intro x hx\n  exact HoldoutLaw.inside hx (by norm_num : {a} ≤ {b}) (by norm_num)",
            )
    if r["status"] == "unresolved":
        return
    points = holdout_shape.grid(w, lambda t: w.point(t, shape=True), rows, r["cells"])
    if r["status"] == "possible":
        b = Q(r["drift"])
        a = _real(Q(r["offset"]))
        for g in holdout_shape.constraints(points, bands, outer=False):
            u, v = vals(*g.limits(b))
            proof.number(f"{u} ≤ {a} ∧ {a} ≤ {v}")
        return
    # Certify coverage of R by the strict excluded intervals. Derivation of the
    # open endpoints from the nodes is independently replayed by the Python audit.
    conditions = []
    for _, _, l, h in r["forbidden"]:
        terms = []
        if l is not None:
            terms.append(f"b ≤ {_real(Q(l))}")
        if h is not None:
            terms.append(f"{_real(Q(h))} ≤ b")
        conditions.append("(" + (" ∨ ".join(terms) or "False") + ")")
    proof.claim("∀ b : ℝ, " + " → ".join([*conditions, "False"]), "intro b\n  grind")


def certificate(report):
    r = holdout.audit(report)
    p = Problem.load(r["input"])
    proof = Certificates()
    for name, w in p.models.items():
        x, y, a = vals(w.cosine, w.sine, w.norm)
        proof.number(f"0 ≤ {a} ∧ {x}^2+{y}^2 ≤ {a}^2")
        if not p.series:
            continue
        for label, rows in p.series.items():
            item = r["models"][name]["series"][label]
            f = item["full"]
            worst = max(rows, key=lambda n: Q(f["rows"][n]["required"][0]))
            for n in rows if len(rows) <= 16 else [worst]:
                full(proof, p, w, rows[n], f["rows"][n])
            calibration(proof, p, rows, f)
            shape(proof, p, w, rows, item["shape"])
    return (
        "-- Selected fixed and offset tests, compiled intercepts or slope coverage.\n"
        "-- Data reduction, phase enclosures and construction of interval endpoints are external.\n"
        "import PhysicsCAS.Holdout\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
