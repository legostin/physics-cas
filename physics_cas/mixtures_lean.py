"""Prove inverse thresholds when the dual has a supported sparse form."""

import sympy as sp

from .layered_lean import CHECK, Calculation, exact
from .synthesis_lean import Proof, _real
from .validated import Unresolved

Q = sp.Rational


class InverseProof(Proof):
    def finish(self):
        return (
            super()
            .finish()
            .replace("import PhysicsCAS\n", "import PhysicsCAS.Mixtures\nopen Layered\n")
            .replace("maxHeartbeats 2500000", "maxHeartbeats 14000000", 1)
        )


def _lower(x):
    return sp.floor(x * 10**5) / 10**5


def _compile(p, out, proof):
    calc = Calculation()
    d, M = p.times[-1], p.mass
    y = [a - e for _, a, e in p.rows]
    x = [a + e for _, a, e in p.rows]
    r = _lower(Q(out["threshold"]["lower"]))
    if r <= 0 or p.profiles or p.target <= 0:
        raise Unresolved()

    def decay(t, m):
        return calc.exp(f"-{_real(t)} * {_real(m)}", -t * m)

    def drop(m):
        return calc.sub(exact(1), decay(d, m))

    condition = ""
    read = f"Layered.readAt s m w v o {_real(M)}"
    hx = f"{read} 0 ≤ {_real(x[0])}"
    hz = f"{_real(y[-1])} ≤ {read} {_real(d)}"
    args = f"(r:={_real(r)}) (t:={_real(p.target)})"
    if x[0] - y[-1] + r * (box := drop(M)).hi < p.target:
        condition = f"{hx} → {hz} →"
        intro = "hx hz"
        rule = f"Mixtures.extremes {args} s m w v o {_real(M)} {_real(d)} hx hz {box.name}"
        kind = "EXTREMES"
    else:
        if not p.support:
            raise Unresolved()
        case = next(z for z in out["cases"] if z["cap"] == out["threshold"]["source"])
        coeffs = [Q(a[0]) for a in case["certificate"]["weights"]]
        positive = [i for i, z in enumerate(coeffs[1:-1], 1) if z > 0]
        negative = [i for i, z in enumerate(coeffs[1:-1], 1) if z < 0]
        if len(positive) != 1 or len(negative) != 1 or coeffs[-1] >= 0:
            raise Unresolved()
        i, j = positive[0], negative[0]
        if i >= j:
            raise Unresolved()
        b, c = p.times[i], p.times[j]

        def enlarge(v):
            return (sp.ceiling((-v) * 10**10) + 1) / 10**10

        B, C = enlarge(coeffs[j]), enlarge(coeffs[-1])

        def response(m):
            first = decay(b, m)
            return calc.add(
                calc.mul(exact(B), calc.sub(first, decay(c, m))),
                calc.mul(exact(C), calc.sub(first, decay(d, m))),
            )

        box = response(M)
        if B * (x[i] - y[j]) + C * (x[i] - y[-1]) + r * box.hi >= p.target:
            raise Unresolved()
        params = " ".join(map(_real, (b, c, d, B, C)))
        for label, m in zip(("lo", "hi"), p.support, strict=True):
            value, goal = response(m), drop(m)
            if goal.hi >= value.lo:
                raise Unresolved()
            calc.lines.append(
                f"have {label} : Layered.dropAt {_real(d)} {_real(m)} < Mixtures.response {params} {_real(m)}  :=\n"
                f"    lt_of_le_of_lt {goal.name}.2 (lt_of_lt_of_le (by norm_num) {value.name}.1)"
            )
        l, u = map(_real, p.support)
        condition = f"""(∀ i ∈ s, {l} ≤ m i ∧ m i ≤ {u}) → (∀ i ∈ s, 0 ≤ w i) →
  {read} {_real(b)} ≤ {_real(x[i])} → {_real(y[j])} ≤ {read} {_real(c)} →
  {hz} →"""
        intro = "hm hw hx hy hz"
        rule = f"""Mixtures.threshold {args} (b:={_real(b)}) (c:={_real(c)}) (d:={_real(d)})
    (B:={_real(B)}) (C:={_real(C)}) (l:={l}) (u:={u}) s m w v o {_real(M)}
   {CHECK * 6} lo hi hm hw hx hy hz {box.name}"""
        kind = "THREE_READINGS"
    if box.hi <= 0:
        raise Unresolved()
    steps = "\n  ".join(
        [f"intro s m w v o hv {intro} level", *calc.lines, f"exact {rule} hv{CHECK * 2} level"]
    )
    premises = f"""∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ), 0 ≤ v →
  {condition}
  {_real(p.target)} ≤ (∑ i ∈ s, w i * Layered.dropAt {_real(d)} (m i)) →"""
    proof.claim(f"{premises}\n  {_real(r)} < v", steps)
    out["threshold"]["claim"] = {"kind": kind, "strict_lower": str(r), "quantity": "total"}
    return premises, f"s m w v o hv {intro} level", r


def _witness(p, out, proof):
    """A second, constructive claim. Expose both rates and all the bands."""
    data = out["threshold"].get("witness")
    if not p.support or p.profiles or not data or len(data["modes"]) != 2:
        raise Unresolved()
    r, s = (Q(item["rate"]) for item in data["modes"])
    if not r <= p.low < p.high <= s:
        raise Unresolved()

    def nearby(x):
        return sp.floor(Q(x) * 10**13 + sp.S.Half) / 10**13

    a, b = [nearby(item["weight"]) for item in data["modes"]]
    b += Q(2, 10**12)
    v, o = nearby(data["vector"]), nearby(data["offset"])
    upper = sp.ceiling(v * 10**5) / 10**5
    modes = [(r, a), (s, b)]
    constants = list(map(_real, (a, b, v, o)))
    equations = []
    lemmas = []
    for i, (t, (_, y, e)) in enumerate(zip(p.times, p.rows, strict=True)):
        calc = Calculation()

        def signal_at(w, m, t=t, calc=calc):
            if t == 0:
                return exact(w)
            growth = calc.exp(f"-{_real(m)} * {_real(t)}", -m * t)
            return calc.mul(exact(w), growth)

        first, second = [signal_at(w, m) for m, w in modes]
        z = calc.add(calc.sub(calc.add(first, second), signal_at(v, p.mass)), exact(o))
        if z.lo < y - e or z.hi > y + e:
            raise Unresolved()

        def band(args, t=t, y=y, e=e):
            u, w, f, c = args
            return f"""{_real(y - e)} ≤ {u} * Real.exp (-{_real(r)} * {_real(t)}) +
      {w} * Real.exp (-{_real(s)} * {_real(t)}) - {f} * Real.exp (-{_real(p.mass)} * {_real(t)}) +
      {c} ∧ {u} * Real.exp (-{_real(r)} * {_real(t)}) + {w} * Real.exp (-{_real(s)} * {_real(t)}) -
      {f} * Real.exp (-{_real(p.mass)} * {_real(t)}) + {c} ≤ {_real(y + e)}"""

        equations.append("(" + band(("a", "b", "v", "o")) + ")")
        if not t:
            calc.lines.insert(0, "simp only [mul_zero, Real.exp_zero, mul_one]")
        calc.lines.append(
            f"exact ⟨le_trans (by norm_num) {z.name}.1, le_trans {z.name}.2 (by norm_num)⟩"
        )
        lemmas.append(
            f"private theorem sample{i} : {band(constants)} := by\n  " + "\n  ".join(calc.lines)
        )
    calc = Calculation()
    d = p.times[-1]

    def contribution(m, w):
        return calc.mul(exact(w), calc.sub(exact(1), calc.exp(f"-{_real(d)} * {_real(m)}", -d * m)))

    drop = calc.add(*(contribution(m, w) for m, w in modes))
    if drop.lo < p.target:
        raise Unresolved()
    proof.blocks.extend(lemmas)
    goal = f"""∃ a b v o : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ v ∧ v ≤ {_real(upper)} ∧
  {_real(p.support[0])} ≤ {_real(r)} ∧ {_real(r)} ≤ {_real(p.low)} ∧
  {_real(p.high)} ≤ {_real(s)} ∧ {_real(s)} ≤ {_real(p.support[1])} ∧
  {_real(p.target)} ≤ a * Layered.dropAt {_real(d)} {_real(r)} +
    b * Layered.dropAt {_real(d)} {_real(s)} ∧
  """ + " ∧\n  ".join(equations)
    samples = ", ".join(f"sample{i}" for i in range(len(equations)))
    proof.claim(
        goal,
        "\n  ".join(
            [
                *calc.lines,
                f"exact ⟨{', '.join(constants)}, "
                + "by norm_num, " * 8
                + f"le_trans (by norm_num) {drop.name}.1, {samples}⟩",
            ]
        ),
    )
    out["threshold"]["construction"] = {
        "upper": str(upper),
        "vector": str(v),
        "offset": str(o),
        "modes": [{"rate": str(m), "weight": str(w)} for m, w in modes],
    }


def proof(p, out):
    result = InverseProof()
    if out.get("threshold", {}).get("source") is not None:
        try:
            _compile(p, out, result)
            _witness(p, out, result)
        except Unresolved:
            pass
    return result
