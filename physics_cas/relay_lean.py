"""Real inequalities for a transferred signal. Range construction is external."""

from fractions import Fraction as Q

from . import relay
from . import relay_fit as fit
from .campaign_lean import Certificates
from .mixing_lean import real

LEMMAS = tuple(
    "RelayLaw." + s
    for s in (
        "necessary",
        "sufficient",
        "every",
        "pairs",
        "inverse",
        "lower",
        "adverse",
        "cone",
        "mix",
        "retain",
    )
)


def threshold(proof, rows, ext, test, every):
    # Verify the optimality obstruction after elimination of the common level.
    lo, hi = map(Q, test["required"])
    proof.number(f"0 ≤ {real(lo)} ∧ {real(lo)} ≤ {real(hi)}")
    if lo:
        outer = fit.faces(rows, ext, every, False)
        i, j = fit.level(outer, lo)["active"]
        l, _, u = outer[i]
        _, h, v = outer[j]
        proof.claim(
            f"∀ k d : ℝ, {real(l)} - k*{real(u)} ≤ d → d ≤ {real(h)} + k*{real(v)} → {real(lo)} ≤ k",
            "intro k d hl hh\n  linarith only [hl,hh]",
        )


def strict(proof, rows, models, bound):
    i, j = bound["pair"]
    r, s = rows[i], rows[j]
    a, b = models

    def limits(m):
        tab = models[m]["inferred"]["extrema"]
        return real(tab[i][1]), real(tab[j][0]), real(bound["slopes"][m])

    def gate(t):
        return f"RelayLaw.Gate {real(t.y)} {real(t.sigma)} {real(t.rounding)} k"

    x, y, c = limits(a)
    u, v, w = limits(b)
    base = real(bound["base"])
    proof.number(f"0 < {c} ∧ 0 < {w}")
    proof.claim(
        f"∀ A B k d x y u v : ℝ, 0 ≤ A → 0 ≤ B →\n    x ≤ {x} → {y} ≤ y → u ≤ {u} → {v} ≤ v →\n    "
        f"{gate(r)} (d+(A*x+B*u)) →\n    {gate(s)} (d+(A*y+B*v)) →\n    "
        f"{base} + A*{c} + B*{w} ≤ k",
        "intro A B k d x y u v hA hB hx hy hu hv hr hs\n  "
        "exact RelayLaw.mix (by norm_num) (by norm_num) hA hB\n    "
        "(by linarith only [hx,hy]) (by linarith only [hu,hv]) hr hs",
    )


def gain(proof, curve):
    # At the first minimum a nonnegative slope is active. Unless the
    # breakpoint is zero, the previous line supplies the other inequality.
    lines = curve["segments"]
    x = Q(curve["best"]["magnitude"])
    j = next(i for i, row in enumerate(lines) if Q(row[0]) == x)
    active = lines[max(0, j - 1) : j + 1]
    constraints = "".join(f"{real(b)} + {real(m)} * c ≤ k → " for _, b, m, _ in active)
    hs = " ".join(f"h{i}" for i in range(len(active)))
    proof.claim(
        f"∀ c k : ℝ, 0 ≤ c → {constraints}{real(curve['best']['required'])} ≤ k",
        f"intro c k hc {hs}\n  linarith only [hc,{hs.replace(' ', ',')}]",
    )


def certificate(report):
    r = relay.audit(report)
    proof = Certificates()
    _, _, tol, waves, _, _ = relay.parse(r["input"])
    for wave in waves.values():
        proof.number(f"{real(wave.m)}^2 + {real(wave.n)}^2 = 1")
    for label, channel in r.get("channels", {}).items():
        rows = relay.readings(r["input"]["observations"][label])

        def check(wave, c, value, rows=rows):
            sig = fit.Signal(wave, Q(c))
            ext = {i: fit.trace(sig, t.l, t.r, tol) for i, t in rows.items()}
            threshold(proof, rows, ext, value["some"], False)
            threshold(proof, rows, ext, value["every"], True)

        check(next(iter(waves.values())), 0, channel["null"])
        for n, m in channel["models"].items():
            for c, value in m["fixed"].items():
                check(waves[n], c, value)
            for sign in ("positive", "negative"):
                gain(proof, m["inferred"][sign]["outer"])
        if len(waves) == 2 and channel["after_opening"]["adverse"]:
            point = real(channel["null"]["some"]["level_at_upper"])
            k = real(channel["null"]["some"]["required"][1])
            for row in rows.values():
                proof.number(
                    f"|{point}-{real(row.y)}| ≤ {k}*{real(row.sigma)}+{real(row.rounding)}"
                )
            strict(proof, rows, channel["models"], channel["after_opening"]["adverse"][0])
    return (
        "-- Active lower bounds on the common level problem. For a two-signal obstruction,\n"
        "-- also check the constant witness and the lower bound for all nonnegative gains.\n"
        "-- Inputs, interval enclosures, LP construction and the physical law remain external.\n"
        "import PhysicsCAS.Relay\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
