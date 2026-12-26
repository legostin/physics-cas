"""Build one theorem for a corrupted measurement of unknown index."""

import json
from fractions import Fraction as Q

from physics_cas import tone, tone_lean
from physics_cas.campaign_lean import Certificates
from physics_cas.synthesis_lean import _real
from physics_cas.tone_circle import Cut, check

from .tone_controls import check_losses
from .tone_inputs import RESPONSE, ROOT, SUPPORT


def loss_theorem(results):
    info = json.loads((ROOT / "reports/tone/source.json").read_text())
    cap = Q(check_losses(results, info)["single_loss"])
    registry = info["leave_one_out"]["cover"]
    proof = Certificates()
    supports = []
    premises = []
    branches = []
    for i, name in enumerate(("line400", *SUPPORT)):
        r = tone.audit(results[name])
        check(Q(r["input"]["response"]) == RESPONSE)
        rows = sorted({Cut.read(v) for v in r["input"]["cuts"]})
        theorem, ids = tone_lean.project(proof, rows, r["outer"], RESPONSE)
        deps = registry[name]["dependencies"]
        footprint = sorted({a for k in ids for a in deps[str(k)]})
        supports.append(footprint)
        facts = [tone_lean.seen(rows[k]) for k in ids]
        premises.append(f"(bad ∉ {footprint} → (" + " ∧\n      ".join(facts) + "))")
        args = " ".join(f"p{j}" for j in ids)
        branches.append(
            f"· obtain ⟨{args.replace(' ', ', ')}⟩ := h{i} free\n"
            f"    exact le_trans (check{theorem} A x y hA circle {args}) (by norm_num)"
        )
    fact = "∀ (bad : ℕ) (A x y : ℝ), 0 ≤ A → x^2+y^2=1 →\n    "
    fact += " →\n    ".join([*premises, f"A / {_real(RESPONSE)} ≤ {_real(cap)}"])
    clear = " ∨ ".join(f"bad ∉ {s}" for s in supports)
    steps = [
        "intro bad A x y hA circle " + " ".join(f"h{i}" for i in range(len(supports))),
        f"have available : {clear} := by",
        f"  by_cases hb : bad ∈ {supports[0]}",
        "  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb",
        "    rcases hb with " + " | ".join("rfl" for _ in supports[0]) + " <;> decide",
        "  · exact Or.inl hb",
        "rcases available with " + " | ".join("free" for _ in supports),
        *branches,
    ]
    proof.claim(fact, "\n  ".join(steps))
    return (
        "-- Universal bound for at most one faulty index. Dependencies and contrasts are input.\n"
        "import PhysicsCAS.Tone\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in tone_lean.LEMMAS)
    )
