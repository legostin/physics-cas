"""Guard the selected design and explicit failures of stronger conjectures."""

from fractions import Fraction as Q

from physics_cas.campaign_lean import Certificates
from physics_cas.mirror_lean import finish
from physics_cas.synthesis_lean import _real

from .mirror_controls import charges, raw_axis
from .mirror_inputs import two_sources


def design_proof():
    c = charges()
    proof = Certificates()

    def row(left, right):
        x, y, a = [u - v for u, v in zip(c[left], c[right], strict=True)]
        return f"(MirrorLaw.mix x {_real(x)} {_real(y)})", _real(a)

    s, A = row("Sun", "Earth")
    t, T = row("Ti", "V")
    p, a = row("Be", "V")
    q, b = row("V", "Pt")
    proof.claim(
        f"∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0.03685 ≤ {s} ∧ |{A}| ≤ 0.001337 ∧ "
        f"0.0001717 ≤ {t} ∧ |{T}| ≤ 0.00000956",
        "intro x lo hi\n  unfold MirrorLaw.mix\n  refine ⟨?_,?_,?_,?_⟩ <;> first | norm_num; done | linarith",
    )
    proof.claim(
        f"∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < |{p}|+|{q}| ∧ (|{p}|+|{q}|)*0.001065 ≤ |{a}*{q}-{b}*{p}|",
        "intro x lo hi\n  unfold MirrorLaw.mix\n"
        "  rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]\n"
        "  constructor <;> linarith",
    )
    proof.claim(
        f"∀ x D e z : ℝ, 0 ≤ x → x ≤ 1 → 5/6 ≤ |D| → |e| ≤ 7 → 0 ≤ z →\n"
        f"  (4.64/10^7) * (|e| * z) ≤ 2*(D*{s}+e*{A})*(D*{t}+e*{T})*z",
        "intro x D e z hl hh hd he hz\n  have values := check0\n  unfold claim0 at values\n"
        "  obtain ⟨s,A,t,T⟩ := values x hl hh\n  exact MirrorLaw.signs hd he s A t T hz",
    )
    h = "∀ x D e z u v M : ℝ, 0 ≤ x → x ≤ 1 → 5/6 ≤ |D| → |e| ≤ 7 → 0 ≤ z →\n"
    h += f"  u-v=D*{s}+e*{A} →\n"
    h += "".join(
        f"  |2*{source}*(D*{i}+e*{j})*z| ≤ M →\n"
        for source in ("u", "v")
        for i, j in [(p, a), (q, b)]
    )
    h += "  0.02134*0.001065*(|e| * z) ≤ M"
    proof.claim(
        h,
        "intro x D e z u v M hl hh hd he hz huv hu ht hj hk\n"
        "  have c := check0\n  have d := check1\n  unfold claim0 at c\n  unfold claim1 at d\n"
        "  obtain ⟨s,A,-,-⟩ := c x hl hh\n  obtain ⟨hp,hq⟩ := d x hl hh\n"
        "  have g := MirrorLaw.sourceGap hd he s A\n  rw [← huv] at g\n"
        "  exact MirrorLaw.twoSources hz (by norm_num) g (MirrorLaw.pairGate hz hp hq hu ht)\n"
        "    (MirrorLaw.pairGate hz hp hq hj hk)",
    )
    return finish(proof)


def counterexamples(trials):
    proof = Certificates()
    p = two_sources()
    for name, v in sorted(trials.items()):
        row = p["bodies"]
        if name in p["source"]:
            q, a, g = Q(row[name]["qcd"]), Q(row[name]["alpha"]), 1
        else:
            i, j = p["pairs"][name]
            q, a = [Q(row[i][k]) - Q(row[j][k]) for k in ("qcd", "alpha")]
            g = 0
        volume, (y, l, c) = raw_axis(v["tracks"], v["wrapping"])
        k, u = _real(Q(v["K"])), _real(Q(v["H"]))
        proof.number(f"5 ≤ {k} ∧ {k} ≤ 7")
        proof.number(f"{u} = (77*{_real(y)} + 23*{_real(l)})/100 ∧ {u} ≠ 0")
        proof.number(f"{k}*{_real(c)}*{_real(q)} + {u}*{_real(a)} + {_real(Q(g * volume, 2))} = 0")
    return finish(proof)
