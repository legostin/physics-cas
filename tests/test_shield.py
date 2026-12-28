import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from physics_cas import commands, lab, predict, shield, shield_lean, workflow
from physics_cas.shield_fourier import Group, residual, schemes, words
from physics_cas.shield_mass import direction, root_lower
from physics_cas.shield_modes import fit
from research.predict_inputs import load as clock
from research.shield_audit import effect, expand
from research.shield_checks import KEYS, PROOFS, validate
from research.shield_figure import figure
from research.shield_inputs import EX, FLOW, LOCAL, OUT, PAIRS, ROOT, load


def saved(name):
    return json.loads((OUT / f"{name}.json").read_text())


class Modes(unittest.TestCase):
    def test_reconstruct(self):
        rows = {"u": (1, 0, 1), "v": (0, 1, 0)}
        self.assertIsNone(fit([(1, 0), (0, 1)], rows))
        self.assertIsNone(fit([(1, 0), (2, 0)], rows))
        self.assertEqual(
            fit([(1, 1), (1, -1)], rows), {"u": (Q(1, 2), Q(1, 2)), "v": (Q(1, 2), Q(-1, 2))}
        )

    def test_unique(self):
        r = shield.study(load("trial"))
        s = r["response"]
        self.assertEqual(s["search"]["at_minimum"], 1)
        self.assertEqual(s["modes"], [[1, -1], [1, 1]])
        self.assertEqual(s["coefficients"]["gauge"], ["-1/2", "1/2"])

    def test_three(self):
        z = shield.study(load("triple"))
        self.assertEqual(z["test"]["minimum_at_least"], 12)
        self.assertTrue(z["test"]["sharp"])
        self.assertEqual(len(z["response"]["modes"]), 3)
        self.assertEqual(shield.study(load("extra"))["test"]["copies"], 7)

    def test_degenerate(self):
        for t in ({}, {"field": [0, 0, 0]}, {"field": [1, 0]}, {"field": [1, 2, True]}):
            with self.assertRaises(ValueError):
                shield.study({"hessians": t, "degree": 1})
        for v in (
            {"modes": [[1, 1]]},
            {"modes": [[1, 0], [1, 0]]},
            {"profile": "mixPPP"},
            {"modes": [[2, 0], [1, -1]], "radius": 3},
            {"degree": 0},
            {"degree": False},
            {"wrong": 2},
            {"budget": 129},
            {"radius": 0},
            {"scheme": [8, 1, 3], "budget": 10},
        ):
            with self.assertRaises(ValueError):
                shield.study(load("simple") | v)

    def test_import(self):
        p = predict.study(clock("order_base"))
        for k in ("eight", "five", "last", "skew"):
            z = shield.generate(p, load(k))
            self.assertEqual(z, saved(k))
            self.assertNotIn("period", z["input"]["probe"])
        for v in (
            {"geometry": {}},
            {"profile": "bad"},
            {"probe": {"fraction": 1}},
            {"probe": {"ratio": "0.1"}},
        ):
            with self.assertRaises(ValueError):
                shield.generate(p, load("five") | v)


class Phases(unittest.TestCase):
    def test_group(self):
        for n in range(1, 14):
            unique = set()
            for g in schemes(n):
                nodes = frozenset(g.nodes())
                self.assertEqual(len(nodes), n)
                self.assertNotIn(nodes, unique)
                unique.add(nodes)
                for a, b in nodes:
                    for x, y in nodes:
                        self.assertIn(((a + x) % 1, (b + y) % 1), nodes)
            self.assertEqual(len(unique), sum(a for a in range(1, n + 1) if not n % a))

    def test_phases(self):
        rng = Random(283)
        for _ in range(140):
            n = rng.randint(1, 25)
            g = rng.choice(list(schemes(n)))
            freq = tuple(rng.randint(-14, 14) for _ in range(2))
            nodes = g.nodes()
            _, p = residual(nodes, [Q(1)] * n, freq)
            self.assertEqual(g.survives(freq), any(p))
            w = [Q(rng.randint(1, 10)) for _ in nodes]
            _, p = residual(nodes, w, freq)
            z = effect([(*t, x) for t, x in zip(nodes, w, strict=True)], freq)
            self.assertEqual(list(map(Q, z)) if isinstance(z, list) else [z], p if z else [Q(0)])

    def test_direct_expansion(self):
        for modes in (((1, 0), (0, 1)), ((1, 0), (0, 1), (1, -1)), ((2, 1), (3, -2), (-1, 3))):
            expected = {}
            for powers in product(range(5), repeat=len(modes)):
                if sum(powers) <= 4:
                    for p in expand(modes, powers):
                        expected[p] = min(expected.get(p, 99), sum(powers))
            self.assertEqual({p: len(w) for p, w in words(modes, 4).items() if w}, expected)

    def test_minima(self):
        for d in range(1, 11):
            for models, n in (
                ({"field": [1, 0, 0]}, d + 1),
                (LOCAL, ((d + 1) ** 2 + 1) // 2),
                (LOCAL | {"electron": [1, 0, 0]}, (3 * (d + 1) ** 2 + 3) // 4),
            ):
                r = shield.study({"degree": d, "hessians": models})
                z = r["test"]
                self.assertEqual(z["minimum_at_least"], n)
                self.assertEqual(z["copies"], n)
                self.assertTrue(z["sharp"])
                self.assertEqual(z["first"]["order"], d + 1)

    def test_insufficient(self):
        d = load("simple") | {"budget": 7}
        z = shield.study(d)
        self.assertEqual(z["status"], "insufficient")
        self.assertNotIn("scheme", z["test"])

    def test_twin(self):
        r = shield.study(load("simple") | {"scheme": [2, 1, 1]})
        self.assertEqual(r["status"], "exposed")
        self.assertEqual(r["test"]["first"]["mean_coefficient"], ["1/4"])
        self.assertEqual(r["test"]["through"], 1)
        x = shield.study(load("simple") | {"scheme": [8, 1, 1]})
        self.assertEqual(x["test"]["first"]["order"], 2)

    def test_perturb(self):
        base = shield.study(load("simple"))
        for name in ("unequal", "scaled", "phase", "missing", "common"):
            r = shield.observe(base, load(name))
            self.assertEqual(r["status"], "cancelled" if name == "scaled" else "exposed")
            with self.assertRaises(ValueError):
                shield.observe(r, load("missing"))
        self.assertEqual(
            shield.observe(base, load("common"))["test"]["first"]["mean_coefficient"], ["-1/4"]
        )

    def test_reject(self):
        x = shield.study(load("simple"))
        for c in (
            {"weights": {"1": -2}},
            {"weights": {"0": 0}},
            {"weights": {"02": 1}},
            {"common": "absent"},
            {"shifts": {"1": [1, "1/1024"]}},
            {"shifts": {"0": [1, 0]}},
            {"shifts": {"8": [0, 1]}},
            {"shifts": {"4": [1]}},
            {},
        ):
            with self.assertRaises(ValueError):
                shield.observe(x, {"changes": c})
        for q in ([0, 1, 0], [2, 3, 2], [2, -2, 0], [True, 1, 0], [9, 1]):
            with self.assertRaises(ValueError):
                Group.parse(q)


class Mass(unittest.TestCase):
    def test_rank(self):
        def axis(*xs):
            return direction([{"mean_hessian": x} for x in xs])

        self.assertEqual(axis((1, 0, 0))["kind"], "singular")
        self.assertEqual(axis((1, 0, 1))["kind"], "isotropic")
        self.assertEqual(axis((1, -1, 1), (1, 1, 1))["mixed_squared"], "0")
        self.assertEqual(axis((1, 0, 0), (0, 0, 1))["mixed_squared"], "1")
        self.assertEqual(axis((1, 1, 1), (1, 0, 0))["kind"], "unfixed")

    def test_ratio(self):
        x = saved("five")
        self.assertEqual(x["clock"]["mixed_squared_upper"], "16/25")
        self.assertEqual(saved("fivecap")["clock"]["status"], "refuted")
        self.assertEqual(saved("skewcap")["clock"]["status"], "unresolved")
        y = deepcopy(x["input"])
        y["probe"]["ratio"] = "40.052"
        self.assertEqual(shield.study(y)["clock"]["status"], "unresolved")

    def test_fraction(self):
        d = saved("eight")["input"]
        d["probe"]["fraction"] = "0.16"
        self.assertEqual(shield.study(d)["clock"]["status"], "refuted")
        d["probe"]["fraction"] = "0.161"
        self.assertEqual(shield.study(d)["clock"]["status"], "unresolved")

    def test_sqrt(self):
        for x in [Q(0), Q(1, 15), Q(2), Q(23, 7), Q(799) ** 2]:
            y = root_lower(x)
            self.assertLessEqual(y * y, x)
            self.assertGreater((y + Q("1e-24")) ** 2, x)

    def test_diagonal(self):
        w = saved("eight")
        self.assertEqual(w["test"]["solutions"], [[4, 2, 2], [8, 1, 3], [8, 1, 5]])
        self.assertEqual(w["clock"]["status"], "refuted")
        self.assertGreater(Q(w["clock"]["demand"]), 16)
        for tag in PAIRS[::2]:
            self.assertEqual(saved(tag)["mass"]["mixed_squared"], "0")
        for tag in ("skew", "reverse"):
            self.assertEqual(saved(tag)["mass"]["kind"], "unfixed")


class Publication(unittest.TestCase):
    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/shield.json").read_text())
        r = flow["results"]
        for name in KEYS:
            self.assertEqual(r[name], saved(name))
        z = validate(r)
        self.assertEqual(z, saved("controls"))
        self.assertEqual(figure(r, z), (OUT / "copies.svg").read_text())

    def test_lean(self):
        for k in PROOFS:
            v = shield_lean.certificate(saved(k))
            self.assertEqual(v, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", v)
            self.assertNotIn("sorry", v)

    def test_mutation(self):
        for path in ("test", "mass", "clock", "response"):
            z = saved("eight")
            z[path]["untrusted"] = True
            with self.assertRaises(ValueError):
                shield.audit(z)
            with self.assertRaises(ValueError):
                shield_lean.certificate(z)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "five.json")["ok"])
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
            p = Path(temp) / "base.json"
            q = Path(temp) / "out.json"
            e = Path(temp) / "proof.lean"
            self.assertEqual(
                shield.main([str(EX / "simple.toml"), "--json", str(p), "--emit", str(e)]), 0
            )
            self.assertEqual(e.read_text(), (EX / "simple.lean").read_text())
            self.assertEqual(
                shield.main(
                    ["--resume", str(p), "--read", str(EX / "unequal.toml"), "--json", str(q)]
                ),
                0,
            )
            self.assertEqual(shield.main(["--audit", str(q)]), 0)
            self.assertEqual(shield.main(["--replay", str(q)]), 0)
            self.assertEqual(json.loads(q.read_text())["status"], "exposed")
