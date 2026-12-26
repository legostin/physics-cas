"""Checked phase coverage for the necessary amplitude bound, with arithmetic witnesses."""

from fractions import Fraction as Q

from . import tone
from .campaign_lean import Certificates
from .synthesis_lean import _real
from .tone_circle import Cut, direction, rotate

LEMMAS = tuple(
    f"ToneLaw.{name}"
    for name in (
        "quarter",
        "circle",
        "bernstein",
        "arc",
        "rot1",
        "rot2",
        "rot3",
        "eliminate",
        "combine",
        "windows",
        "projection",
    )
)


def compress(rows, result):
    lo = Q(result["reciprocal"][0])
    arcs = []
    for j, u, v, i in result["cover"]:
        a, b = map(Q, (u, v))
        if arcs and arcs[-1][0] == j and arcs[-1][3] == i:
            prev = arcs[-1][1]
            if rows[i].at(direction(j, prev, b), 1) >= lo:
                arcs[-1] = (j, prev, b, i)
                continue
        arcs.append((j, a, b, i))
    return arcs


def seen(row, j=None):
    c, s = (row.c, row.s) if j is None else rotate(row.c, row.s, (-j) % 4)
    xy = "x y" if j is None else "(ToneLaw.px t) (ToneLaw.py t)"
    return f"ToneLaw.Seen A {_real(c)} {_real(s)} {_real(row.h)} {_real(row.delta)} {xy}"


def project(proof, rows, result, response):
    first = len(proof.claims)
    bound = Q(result["upper"])
    arcs = compress(rows, result)
    ids = []
    for j in range(4):
        group = [(a, b, k) for q, a, b, k in arcs if q == j]
        used = sorted({i for _, _, i in group})
        ids.append(used)
        fact = "∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →\n    "
        fact += " →\n    ".join([*(seen(rows[k], j) for k in used), f"A ≤ {_real(bound)}"])
        steps = ["intro A t hA left right " + " ".join(f"s{k}" for k in used)]
        left = "left"
        for m, (a, b, k) in enumerate(group):
            last = b == 1
            right = "right" if last else f"h{m}"
            if not last:
                steps.append(f"by_cases {right} : t ≤ {_real(b)}")
            prefix = "" if last else "· "
            steps.append(
                prefix + f"exact ToneLaw.arc hA (by norm_num) (by norm_num) {left} {right} s{k} "
                "(by norm_num [ToneLaw.Tests, ToneLaw.poly])"
            )
            if not last:
                left = f"l{m}"
                steps.append(f"have {left} := (lt_of_not_ge {right}).le")
        proof.claim(fact, "\n  ".join(steps))
    all_used = sorted(set().union(*ids))
    fact = "∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →\n    "
    fact += " →\n    ".join(
        [*(seen(rows[k]) for k in all_used), f"A / {_real(response)} ≤ {_real(bound / response)}"]
    )
    cmds = [
        "intro A x y hA hc " + " ".join(f"s{k}" for k in all_used),
        f"rw [div_le_iff₀ (show 0 < {_real(response)} by norm_num)]",
        f"rw [show {_real(bound / response)}*{_real(response)} = {_real(bound)} by norm_num]",
        "rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩",
    ]
    for j, used in enumerate(ids):
        cmds.append("· obtain ⟨hx,hy⟩ := H")
        cmds.append("  rw [hx,hy] at " + " ".join(f"s{k}" for k in used))
        args = [f"s{k}" if not j else f"(ToneLaw.rot{j} s{k})" for k in used]
        cmds.append("  exact check" + str(j + first) + " A t hA l h " + " ".join(args))
    proof.claim(fact, "\n  ".join(cmds))
    return first + 4, all_used


def certificate(report):
    r = tone.audit(report)
    if r["mode"] == "series":
        # Raw denominators can grow in the affine elimination. The audit
        # above has just regenerated these integers from validated readings.
        rows = [Cut(*map(int, row)) for row in r["cuts"]]
    else:
        rows = sorted({Cut.read(row) for row in r["input"]["cuts"]})
    proof = Certificates()
    if r["upper"] is not None:
        project(proof, rows, r["outer"], Q(r["input"].get("response", 1)))
    for key, sign in (("outer", 1), ("inner", -1)):
        case = r[key]
        w = case["witness"]
        x, y, rho = map(_real, (Q(w["cos"]), Q(w["sin"]), Q(case["reciprocal"][1])))
        proof.number(f"{x}^2+{y}^2=1")
        proof.number(f"0 ≤ {rho}")
        for c in rows:
            proof.number(
                f"{_real(c.c)}*{x}+{_real(c.s)}*{y} ≤ {_real(c.h)}*{rho}+{_real(sign * c.delta)}"
            )
    return (
        "-- Whole-circle cap and witnesses for the compiled contrasts only.\n"
        "-- Exposure bounds, construction of the rows and physical projections are external.\n"
        "import PhysicsCAS.Tone\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
