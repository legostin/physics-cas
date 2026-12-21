"""Quantify over arbitrary real-valued readings and arbitrary second-probe policies."""

from fractions import Fraction as Q
from itertools import combinations

from .measure_lean import real


def formula(signal):
    c, row, _ = signal
    return " + ".join([real(c)] + [f"{real(v)} * x{i}" for i, v in enumerate(row) if v != "0"])


def domain(run, cell):
    rows = []
    for i, (lo, hi) in enumerate(cell["box"]):
        rows.extend([f"{real(lo)} ≤ x{i}", f"x{i} ≤ {real(hi)}"])
    for k, y in run.observed.items():
        p = run.probes[k]
        f = formula(cell["signals"][k])
        rows.extend([f"{real(y - p.error)} ≤ {f}", f"{f} ≤ {real(y + p.error)}"])
    return rows


def predicates(run, ports, models, pairs):
    parts = ["inductive Probe where"]
    for name, v in ports.items():
        parts.append(f"  | {v} -- {name}")
    parts.append("  deriving DecidableEq\n\nopen Probe")
    for i, name in enumerate(models):
        cell = run.report["families"][name]["cells"][0]
        vs = " ".join(f"x{j}" for j in range(len(cell["box"])))
        parts.append(
            f"\n-- {name}\ndef band{i} (p : Probe) (t z {vs} : ℝ) : Prop :=\n  match p with"
        )
        for k, p in ports.items():
            f = formula(cell["signals"][k])
            d = real(run.probes[k].error)
            parts.append(f"  | {p} => z - t*{d} ≤ {f} ∧ {f} ≤ z + t*{d}")
        rows = domain(run, cell) + [f"band{i} p t u {vs}".rstrip(), f"band{i} q t v {vs}".rstrip()]
        intro = f"∃ {vs} : ℝ, " if vs else ""
        parts.append(
            f"\ndef fit{i} (p q : Probe) (t u v : ℝ) : Prop :=\n  {intro}" + " ∧\n    ".join(rows)
        )
        parts.append(
            f"\nprivate theorem swap{i} {{p q : Probe}} {{t u v : ℝ}} (h : fit{i} p q t u v) : fit{i} q p t v u := by"
        )
        args = vs.split() + [f"h{k}" for k in range(len(rows))]
        parts.append("  obtain ⟨" + ", ".join(args) + "⟩ := h")
        parts.append("  exact ⟨" + ", ".join([*args[:-2], args[-1], args[-2]]) + "⟩")
    parts.append(
        "\ndef Common (p q : Probe) (s u v : ℝ) : Prop :=\n  ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ (\n    "
        + " ∨\n    ".join(f"(fit{i} p q t u v ∧ fit{j} p q t u v)" for i, j in pairs)
        + ")"
    )
    parts.append("""
def Identifies (s : ℝ) (p : Probe) (nextProbe : ℝ → Probe) : Prop :=
  ∀ u : ℝ, nextProbe u ≠ p ∧ ∀ v : ℝ, ¬ Common p (nextProbe u) s u v

def Sequential (s : ℝ) := ∃ p f, Identifies s p f
def Fixed (s : ℝ) := ∃ p q, Identifies s p (fun _ => q)

private theorem swapCommon {p q : Probe} {s u v : ℝ} (h : Common p q s u v) :
    Common q p s v u := by
  obtain ⟨t, ht, hts, good⟩ := h
  refine ⟨t, ht, hts, ?_⟩""")
    parts.append("  rcases good with " + " | ".join("⟨a,b⟩" for _ in pairs))
    for k, (i, j) in enumerate(pairs):
        parts.append("  · exact " + inject(k, len(pairs), f"⟨swap{i} a, swap{j} b⟩"))
    return "\n".join(parts)


def inject(index, count, term):
    if index < count - 1:
        term = f"Or.inl ({term})"
    return "Or.inr (" * index + term + ")" * index


def collision(label, p, q, scale, u, hit, models, pairs):
    ids = tuple(sorted(models.index(m) for m in hit["fits"]))
    args = []
    for i in ids:
        point = hit["fits"][models[i]]["values"]
        args.append("⟨" + ", ".join([*map(real, point), "?_"]) + "⟩" if point else "?_")
    term = inject(pairs.index(ids), len(pairs), "⟨" + ", ".join(args) + "⟩")
    return f"""private theorem {label} {{s : ℝ}} (hs : {real(scale)} ≤ s) :
    Common {p} {q} s {real(u)} {real(hit["value"])} := by
  refine ⟨{real(scale)}, by norm_num, hs, {term}⟩
  · norm_num [fit{ids[0]}, band{ids[0]}]
  · norm_num [fit{ids[1]}, band{ids[1]}]"""


def upper(run, ports, models, pairs, data):
    k = max(data["adaptive"], key=lambda k: Q(data["adaptive"][k]["scale"]))
    result = data["adaptive"][k]
    switch = result["switch"]
    fixed = max(data["fixed"], key=lambda k: Q(data["fixed"][k]))
    p, q = map(ports.get, fixed.split())
    a, b = real(result["scale"]), real(data["fixed"][fixed])
    # Work with a disjunction of fit pairs, unpacking existential witnesses explicitly.
    eliminate = "  obtain ⟨t, ht, hts, h⟩ := h\n  rcases h with " + " | ".join(
        "⟨ha,hb⟩" for _ in pairs
    )
    for i, j in pairs:
        for side, m in (("a", i), ("b", j)):
            n = len(run.report["families"][models[m]]["cells"][0]["box"])
            vs = [f"{side}{v}" for v in range(n)] + [f"h{side}"]
            eliminate += (
                "\n  " + ("· " if side == "a" else "  ") + f"simp only [fit{m}, band{m}] at h{side}"
            )
            if n:
                eliminate += "\n    obtain ⟨" + ", ".join(vs) + f"⟩ := h{side}"
        eliminate += "\n    linarith"
    proofs = [
        f"""noncomputable def fixedLimit : ℝ := {b}
noncomputable def adaptiveLimit : ℝ := {a}

private theorem fixedWorks {{s : ℝ}} (hs : s < fixedLimit) : Fixed s := by
  unfold fixedLimit at hs
  refine ⟨{p}, {q}, ?_⟩
  intro u
  dsimp
  refine ⟨by decide, ?_⟩
  intro v h
{eliminate}"""
    ]
    if len(switch) == 1:
        proofs.append("""private theorem adaptiveWorks {s : ℝ} (hs : s < adaptiveLimit) : Sequential s := by
  have h : s < fixedLimit := by simpa [fixedLimit, adaptiveLimit] using hs
  obtain ⟨p,q,hpq⟩ := fixedWorks h
  exact ⟨p,_,hpq⟩""")
    else:
        expr = ports[switch[-1]["probe"]]
        for step in reversed(switch[:-1]):
            expr = f"if u < {real(step['below'])} then {ports[step['probe']]} else {expr}"
        proof = eliminate.replace("\n", "\n  ")
        branches = "\n".join(
            f"  · refine ⟨by decide, ?_⟩\n    intro v h\n  {proof}" for _ in switch
        )
        proofs.append(f"""private theorem adaptiveWorks {{s : ℝ}} (hs : s < adaptiveLimit) : Sequential s := by
  unfold adaptiveLimit at hs
  refine ⟨{ports[k]}, fun u => {expr}, ?_⟩
  intro u
  dsimp
  split_ifs
{branches}""")
    return "\n\n".join(proofs)


def lower(ports, models, pairs, data):
    blocks = []
    lookup = {}
    general = [
        """private theorem adaptiveFails {s : ℝ} (hlim : adaptiveLimit ≤ s) : ¬ Sequential s := by
  unfold adaptiveLimit at hlim
  rintro ⟨p,f,h⟩
  cases p"""
    ]
    for m, p in ports.items():
        tree = data["obstructions"][m]
        scale = data["adaptive"][m]["scale"]
        u = tree["value"]
        general.append(f"  · have t := h {real(u)}\n    cases hq : f {real(u)} <;> rw [hq] at t")
        for n, q in ports.items():
            if m == n:
                general.append("    · exact t.1 rfl")
                continue
            hit = tree["answers"][n]
            label = f"hit_{p}_{q}"
            blocks.append(collision(label, p, q, scale, u, hit, models, pairs))
            general.append(f"    · exact t.2 _ ({label} (by linarith))")
            lookup[m, n] = scale, u, hit["value"], label
    for keys, tree in data["fixed_obstructions"].items():
        m, n = keys.split()
        p, q = ports[m], ports[n]
        scale = data["fixed"][keys]
        hit = tree["answers"][n]
        label = f"both_{p}_{q}"
        blocks.append(collision(label, p, q, scale, tree["value"], hit, models, pairs))
        lookup[m, n] = scale, tree["value"], hit["value"], label
    fixed = [
        """private theorem fixedFails {s : ℝ} (hlim : fixedLimit ≤ s) : ¬ Fixed s := by
  unfold fixedLimit at hlim
  rintro ⟨p,q,h⟩
  cases p <;> cases q"""
    ]
    for m in ports:
        for n in ports:
            if m == n:
                fixed.append("  · exact (h 0).1 rfl")
                continue
            _, u, v, label = lookup[m, n]
            proof = f"{label} (by linarith)"
            if Q(lookup[n, m][0]) < Q(lookup[m, n][0]):
                _, v, u, label = lookup[n, m]
                proof = f"swapCommon ({label} (by linarith))"
            fixed.append(f"  · exact (h {real(u)}).2 {real(v)} ({proof})")
    return "\n\n".join([*blocks, "\n".join(general), "\n".join(fixed)])


def generate(run):
    r = run.report
    data = r.get("two_step", {})
    a, b = data.get("lower"), data.get("upper")
    models = r["survivors"]
    if not a or not b or a["fixed"] != b["fixed"] or a["adaptive"] != b["adaptive"]:
        raise ValueError("Нужны совпадающие границы двух проб")
    for name in models:
        cells = r["families"][name]["cells"]
        if len(cells) != 1 or any(e != "0" for _, _, e in cells[0]["signals"].values()):
            raise ValueError("Для порогов в Lean нужны точные аффинные модели из одной ячейки")
    exclusions = []
    for name, fam in r["families"].items():
        if name in models:
            continue
        cell = fam.get("excluded")
        if cell is None:
            raise ValueError("Не сохранены исходные условия исключения модели")
        vs = " ".join(f"x{i}" for i in range(len(cell["box"])))
        prefix = f"∀ {vs} : ℝ, " if vs else ""
        exclusions.append(
            f"-- {name}\ndef excluded{len(exclusions)} : Prop :=\n  "
            + prefix
            + " →\n    ".join([*domain(run, cell), "False"])
        )
    ports = {k: f"p{i}" for i, k in enumerate(k for k in run.probes if k not in run.observed)}
    pairs = list(combinations(range(len(models)), 2))
    blocks = [
        """-- Real observations, bounded independent errors, and arbitrary policies.
-- Each model may use a different admissible fit to the old observations.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192""",
        *exclusions,
        predicates(run, ports, models, pairs),
        upper(run, ports, models, pairs, a),
        lower(ports, models, pairs, b),
        """theorem thresholds (s : ℝ) :
    (Fixed s ↔ s < fixedLimit) ∧ (Sequential s ↔ s < adaptiveLimit) := by
  constructor
  · exact ⟨fun h => lt_of_not_ge (fun hle => fixedFails hle h), fixedWorks⟩
  · exact ⟨fun h => lt_of_not_ge (fun hle => adaptiveFails hle h), adaptiveWorks⟩""",
    ]
    names = [f"excluded{i}" for i in range(len(exclusions))]
    for i, name in enumerate(names):
        blocks.append(
            f"private theorem drop{i} : {name} := by\n  unfold {name}\n  intros\n  linarith"
        )
    prop = " ∧ ".join([*names, "(Fixed s ↔ s < fixedLimit)", "(Sequential s ↔ s < adaptiveLimit)"])
    proof = "thresholds s"
    if names:
        proof = "⟨" + ", ".join([*(f"drop{i}" for i in range(len(names))), proof]) + "⟩"
    blocks.append(f"""theorem measurements (s : ℝ) :
    {prop} :=
  {proof}

end Generated
#print axioms Generated.measurements
""")
    return "\n\n".join(blocks)
