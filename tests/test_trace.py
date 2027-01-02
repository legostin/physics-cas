"""External checks of the projected constraints and saved conservation proofs."""

import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

from physics_cas import commands, lab, trace, trace_lean, workflow
from physics_cas.trace_conditions import analyze
from physics_cas.trace_projection import VALUE, parse
from research.axial_checks import OBSERVATIONS, archived
from research.axial_inputs import CASES, EX, FLOW, LOCKED, OUT, ROOT, WAVE, load, recipe


def model(name):
    parent, data, _ = CASES[name]
    return model(parent) | data if parent else data


class Trace(unittest.TestCase):
    def test_axial(self):
        m = parse(WAVE)
        q = analyze(m)
        k = m.phase
        self.assertEqual(q.status, "excluded")
        self.assertEqual(q.exceptional, 1)
        for p in (q.flux, q.observable):
            self.assertEqual((p.monomials, p.rows, p.rank, p.tested), (109, 120, 93, 2))
        self.assertEqual(trace.study(WAVE | {"degree": 3})["status"], "unresolved")
        self.assertEqual(trace.study(WAVE | {"order": 1})["status"], "unresolved")
        self.assertEqual(analyze(parse(WAVE | {"guard": "1"})).exceptional, k)
        # Solve the two sign choices independently and compare BOTH projections.
        vals = []
        flux = []
        for sign in [1, -1]:
            a = k / (8 * k + 12) if sign == 1 else -k * (k + 3) / (4 * (k - 1) * (k + 1))
            d = sign * k * a + (k * k - sign * k) / (2 * (1 - k))
            z = a * a - a / (1 - k)
            x = k * k * z
            y = sign * k * z
            sub = dict(zip(m.hidden, (x, y, z, d, a), strict=True))
            for equation in m.equations:
                self.assertEqual(sp.cancel(equation.subs(sub)), 0)
            vals.append(sp.cancel((k + sign) ** 2 * z))
            flux.append(sp.cancel(a + d))
        self.assertEqual(
            {sp.cancel(f.subs(k, -2)) for f in vals},
            {sp.Rational(1, 12), -sp.Rational(1, 4)},
        )
        for roots, projection in ((vals, q.observable), (flux, q.flux)):
            expected = sp.prod(VALUE - j for j in roots)
            ratio = sp.cancel(projection.answer.polynomial / expected)
            self.assertFalse(ratio.has(VALUE))
            self.assertNotEqual(ratio.subs(k, -2), 0)
        for v in vals:
            r = sp.cancel(v + m.speed * v.diff(k))
            self.assertEqual(r.subs(k, -2), v.subs(k, -2))
            self.assertFalse(sp.gcd(sp.numer(r), k + 2) == k + 2)

    def test_conservation_identities(self):
        for name in CASES:
            with self.subTest(name=name):
                m = parse(model(name))
                q = analyze(m)
                k = m.phase
                for p, a in ((q.flux, m.flux), (q.observable, m.observable)):
                    if p.answer is None:
                        continue
                    via_rows = sum(
                        b * c for b, c in zip(m.equations, p.answer.multipliers, strict=True)
                    )
                    self.assertEqual(sp.expand(via_rows - p.answer.polynomial.subs(VALUE, a)), 0)
                for h in q.conditions:
                    if h.kind == "regular":
                        c, x, y = h.witness
                        self.assertNotEqual(c, 0)
                        self.assertFalse(c.free_symbols)
                        self.assertEqual(sp.expand(h.polynomial * x + y * m.speed - c), 0)
                    else:
                        target = m.guard if h.kind == "guard" else m.speed
                        self.assertEqual(sp.expand(h.polynomial * h.witness - target), 0)
                for b in q.branches:
                    f = b.polynomial
                    d = m.speed * f.diff(k) - m.growth * VALUE * f.diff(VALUE)
                    self.assertEqual(sp.expand(d - b.derivative), 0)
                    if b.kind == "survives":
                        self.assertEqual(sp.expand(d - b.certificate[0] * f), 0)
                    else:
                        c, x, y = b.certificate
                        self.assertNotEqual(c, 0)
                        self.assertTrue(c.free_symbols <= {k})
                        self.assertEqual(sp.expand(f * x + d * y - c), 0)

    def test_exact_solutions(self):
        # Over Q(s), D=(s/n)*g(s) d/ds and E=0. Choose k=s^n,
        # x=s, w=1/s, t=1. Then Dk=k*g(s), Dw=-g(s)/n*w.
        s = sp.Symbol("s")
        for n in range(1, 5):
            for r in (1, 2, -1):
                g = 1 + r * s**n
                data = LOCKED | {
                    "speed": f"k*(1+({r})*k)",
                    "growth": f"-(1+({r})*k)/{n}",
                    "order": n,
                    "guard": f"k*(1+({r})*k)",
                    "power": n,
                    "equations": {"root": f"x^{n}-k"},
                }
                m = parse(data)
                v = s * g / n
                self.assertEqual(sp.cancel(v * sp.diff(s**n, s) - m.speed.subs(m.phase, s**n)), 0)
                self.assertEqual(
                    sp.cancel(v * sp.diff(1 / s, s) - m.growth.subs(m.phase, s**n) / s), 0
                )
                self.assertEqual(analyze(m).status, "open")
                self.assertEqual(trace.study(data | {"growth": "0"})["status"], "excluded")

    def test_stationary(self):
        self.assertEqual(trace.study(model("shift"))["exceptions"], "k")
        self.assertEqual(trace.study(model("nonzero"))["exceptions"], "1")
        # The k=0 case admits every x when k*(x-1)*x=0. The proof must retain
        # an exception even if all nonexceptional survivors force x=0.
        c = trace.study(model("conditional"))
        self.assertEqual(c["survivors"], "value")
        self.assertEqual(c["exceptions"], "k")
        self.assertIn("∨", trace_lean.certificate(c))
        c = trace.study(model("repeated"))
        self.assertEqual(c["survivors"], "value")
        self.assertEqual([b["multiplicity"] for b in c["branches"]], [2, 2])
        # Saturating k*x=1 would discard its leading coefficient at k=0.
        # This first-order test is conservative at such specializations.
        self.assertEqual(trace.study(model("broken"))["exceptions"], "k")

    def test_invalid(self):
        for extra in (
            {"phase": "x"},
            {"hidden": ["value"]},
            {"phase": "value"},
            {"hidden": []},
            {"hidden": ["x", "x"]},
            {"order": False},
            {"order": 5},
            {"power": 0},
            {"power": 3.5},
            {"degree": 7},
            {"guard": "0"},
            {"growth": "x"},
            {"speed": "k/k"},
            {"flux": "1/x"},
            {"equations": {"row": "x-x"}},
            {"equations": []},
            {"observable": "(x+k)^12*(x+k+1)^12*(x+k+2)^12*(x+k+3)^12"},
            {"degree": 6, "hidden": list("abcdef")},
            {"equations": {"bad name": "k"}},
            {"growth": "k^12*k"},
            {"guard": "sin(k)"},
            {"out": "contract"},
        ):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                trace.study(LOCKED | extra)
        with self.assertRaises(ValueError):
            trace.observe(trace.study(LOCKED), {"hidden": ["z"]})

    def test_forgery(self):
        r = trace.study(model("shift"))
        for k, v in (
            ("extra", 0),
            ("status", "excluded"),
            ("mode", "limit"),
            ("exceptions", "1"),
            ("conditions", []),
            ("branches", []),
            ("observable", {}),
            ("flux", {}),
            ("input", {}),
            ("format", "other"),
            ("power", True),
        ):
            with self.subTest(k=k), self.assertRaises(ValueError):
                trace.audit(r | {k: v})
        r["branches"][0]["witness"][0] = "0"
        with self.assertRaises(ValueError):
            trace_lean.certificate(r)
        r = trace.study(LOCKED)
        r["flux"]["multipliers"]["profile"] = "0"
        with self.assertRaises(ValueError):
            trace.audit(r)


class Archive(unittest.TestCase):
    def test_registry(self):
        self.assertEqual(commands.engine("trace"), trace)
        self.assertEqual(commands.FORMATS[trace.FORMAT], "trace")
        self.assertEqual(FLOW.read_text(), recipe())
        self.assertEqual(workflow.replay(OUT.parent / "workflow/trace.json"), workflow.run(FLOW))

    def test_examples(self):
        for name, (_, data, status) in CASES.items():
            with self.subTest(name=name):
                self.assertEqual(data, load(name))
                r = trace.study(model(name))
                self.assertEqual(r["status"], status)
                path = OUT / f"{name}.json"
                self.assertEqual(path.read_text(), lab.encode(r))
                self.assertEqual(trace.replay(path), r)
                if status == "unresolved":
                    with self.assertRaises(ValueError):
                        trace_lean.certificate(r)
                else:
                    lean = (
                        ROOT / "PhysicsCAS/TraceWave.lean"
                        if name == "wave"
                        else EX / f"{name}.lean"
                    )
                    self.assertEqual(lean.read_text(), trace_lean.certificate(r))

    def test_kernel(self):
        for key in OBSERVATIONS:
            row = json.loads((OUT / (key + ".json")).read_text())
            archived(key, row)
            with self.assertRaises(ValueError):
                archived(key, row | {"sources": {}})
            with self.assertRaises(ValueError):
                archived(key, row | {"verified": ["NANODA_STDIN_ACCEPTED"]})

    def test_cli(self):
        with (
            TemporaryDirectory() as folder,
            redirect_stdout(StringIO()) as out,
            redirect_stderr(StringIO()),
        ):
            report = str(Path(folder) / "source.json")
            lean = str(Path(folder) / "shift.lean")
            self.assertEqual(trace.main([str(EX / "locked.toml"), "--json", report]), 0)
            self.assertEqual(trace.main(["--audit", report]), 0)
            self.assertEqual(
                trace.main(["--resume", report, "--read", str(EX / "shift.toml"), "--emit", lean]),
                0,
            )
            self.assertEqual(Path(lean).read_bytes(), (EX / "shift.lean").read_bytes())
            self.assertEqual(trace.main(["--replay", report]), 0)
            self.assertIn("REPRODUCED", out.getvalue())
            self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
            Path(report).write_text("{}")
            self.assertEqual(trace.main(["--audit", report]), 1)
