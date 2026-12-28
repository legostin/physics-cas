import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, lab, torus, torus_lean, workflow
from physics_cas.shield_fourier import Group, schemes
from physics_cas.torus_masks import integer, phases, powers, solve, translated
from physics_cas.torus_metric import deficit, find, kinetic, power
from physics_cas.vacuum import first
from research.torus_audit import basis, exhaustive, lattice, profile
from research.torus_checks import PROOFS, validate
from research.torus_figure import figure
from research.torus_inputs import EX, FLOW, GROUPS, OUT, ROOT, example, load


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class Products(unittest.TestCase):
    def test_basis_and_carries(self):
        for n in range(1, 42):
            self.assertEqual(powers(n), tuple(map(tuple, basis(n))))

    def test_products_without_pruning(self):
        for d in [[4, 3, 1], [10, 1, 4], [3, 5, 0], [4, 2, 2], [5, 2, 3]]:
            g = Group.parse(d)
            cols, u, ok = lattice(g, basis(g.order))
            self.assertEqual(ok, "positive" in integer(g))
            for include in (True, False):
                m, total = exhaustive(cols, u, include)
                r = solve(g, include)
                self.assertEqual(m, r["masks"])
                self.assertEqual(total, r["searched"])

    def test_integer_obstructions(self):
        for g in (Group(8, 1, 3), Group(7, 1, 6), Group(12, 1, 5)):
            z = integer(g)
            self.assertEqual(z["kind"], "conjugate")
            self.assertTrue(all((x * z["unit"] - y) % 1 == 0 for x, y in g.nodes()))
        for g in (Group(3, 3, 0), Group(4, 3, 1), Group(9, 5, 4), Group(1, 27, 0)):
            z = integer(g)
            self.assertEqual(z["kind"], "odd")
            self.assertTrue(
                all((x * z["unit"] - y) * g.order % z["period"] == 0 for x, y in g.nodes())
            )

    def test_integer_vs_boolean(self):
        d = torus.study(example([3, 5, 0]))
        w = d["products"]["integer"]
        self.assertEqual(w["kind"], "coprime")
        self.assertEqual(d["missing"], ["L", "Y"])
        self.assertEqual(sum(x * y for x, y in zip(w["primes"], w["coefficients"], strict=True)), 1)
        self.assertEqual(d["products"]["masks"]["-1"]["count"], 12)

    def test_both_orientations(self):
        for d in GROUPS[False] + GROUPS[True]:
            g = Group.parse(d)
            z = integer(g)
            self.assertEqual(z["kind"], "half")
            self.assertEqual(sum(map(abs, z["positive"])), 1)
            for m in solve(g, True)["masks"].values():
                self.assertEqual(m["count"], 1)
                for i in range(10):
                    a = translated(g, m["subset"], i)
                    self.assertIn(i, a)
                    self.assertEqual(len(a), len(m["subset"]))

    def test_relax_matching(self):
        g = Group(10, 1, 4)
        m = solve(g, False)["masks"]
        self.assertEqual(m["1"], {"count": 2, "subset": [1, 3, 7, 9]})
        self.assertEqual(m["-1"], {"count": 2, "subset": [5]})
        self.assertEqual(len(phases(g)[0]), 8)
        m["1"]["subset"].append(2)
        self.assertNotIn(2, solve(g, False)["masks"]["1"]["subset"])

    def test_at_ceiling(self):
        g = Group(8, 4, 3)
        r = solve(g, False)
        self.assertEqual(r["searched"], 2**32)
        self.assertTrue(all(t["count"] > 0 for t in r["masks"].values()))

    def test_single_requested_sign(self):
        d = example([16, 1, 4]) | {"extra": 8, "signs": {"one": 1}}
        self.assertEqual(torus.study(d)["status"], "embedded")
        self.assertEqual(torus.study(d | {"signs": {"two": -1}})["status"], "gauge")

    def test_bad_quotient(self):
        self.assertEqual(torus_lean.quotient([-1, 0, 1], [-1, 1]), [1, 1])
        with self.assertRaises(ValueError):
            torus_lean.quotient([1, 0, -1], [1, -1])
        with self.assertRaises(ValueError):
            torus_lean.quotient([1, 0, -1], [1, 1, 1])


class Kinematics(unittest.TestCase):
    def test_common_obstruction(self):
        d = torus.study(example() | {"mass": "volume"})
        self.assertEqual(d["status"], "common")
        self.assertNotEqual(d["phases"][d["other"]], ["0", "0"])
        self.assertNotIn("kinetic", d)

    def test_kinetic_trichotomy(self):
        g = Group(10, 1, 6)
        for a, status in ((-1, "dimension"), (0, "filled"), (1, "excess")):
            x = Q(4, 5) + Q(a, 10**12)
            m = kinetic(g, x, 0, 1)
            self.assertEqual(m["status"], status)
            self.assertEqual(deficit(10, x), Q(m["deficit"]))
            if not a:
                self.assertEqual(m["total"], 10)
            elif a < 0:
                self.assertEqual(m["minimum"], 15)

    def test_no_false_lower_bound(self):
        self.assertEqual(torus.study(example() | {"winding": 1})["status"], "unresolved")
        z = torus.study(example() | {"winding": 1, "extra": 10})["kinetic"]
        self.assertEqual(z["total"], 20)
        self.assertEqual(z["minimum"], 15)
        self.assertEqual(z["extra"]["power"]["order"], 4)

    def test_minimal_completion(self):
        for b in (False, True):
            for j, d in enumerate(GROUPS[b]):
                data = torus.study(example(d))
                self.assertGreater(profile(data), 300)
                m = data["kinetic"]
                r = m["extra"]
                self.assertEqual(m["total"], m["minimum"])
                self.assertEqual(r["slope"], j + 2)
                self.assertEqual(r["wind"], [1, 2] if b else [2, 1])
                self.assertEqual(r["power"]["order"], 3)
                self.assertEqual(Q(m["active"]) / Q(m["target"]), Q(1, 32000))
                self.assertEqual(m["active_power"]["order"], 4)

    def test_find_all_small(self):
        for d in ([4, 2, 2], [5, 2, 2], [10, 1, 6], [3, 5, 0], [7, 1, 4], [4, 3, 1]):
            g = Group.parse(d)
            nodes = g.nodes()
            options = []
            for p in range(5, 16):
                for r, t, h in product(range(1, 4), range(1, 4), range(p)):
                    if first(Group(p, 1, h)) <= 2:
                        continue
                    if all((r * x * p) % 1 == 0 and (h * r * x - t * y) % 1 == 0 for x, y in nodes):
                        options.append((p, max(r, t), r + t, r, t, h))
            found, num, _ = find(g, 15, 3)
            if options:
                p, _, _, r, t, h = min(options)
                self.assertEqual(found, (p, r, t, h))
                self.assertEqual(num, sum(i[0] == p for i in options))
            else:
                self.assertIsNone(found)

    def test_first_power(self):
        for n in range(2, 17):
            for g in schemes(n):
                r = power(g, 1, 1)
                i, j = r["harmonic"]
                self.assertTrue(g.survives((i, j)))
                self.assertEqual(abs(i) + abs(j), r["order"])
                d = r["order"]
                self.assertFalse(
                    any(
                        0 < abs(x) + abs(y) < d and g.survives((x, y))
                        for x, y in product(range(-d, d + 1), repeat=2)
                    )
                )

    def test_derivatives_detect_swaps(self):
        d = torus.study(example())
        d["kinetic"]["extra"]["squares"].reverse()
        with self.assertRaises(ValueError):
            profile(d)

    def test_reject_degenerate_characters(self):
        for g in ([6, 1, 1], [2, 3, 0], [9, 1, 0], [7, 1, 6], [4, 1, 2]):
            with self.assertRaises(ValueError):
                torus.study(example(g))


class Interface(unittest.TestCase):
    def test_bad_input(self):
        for change in (
            {"include": 1},
            {"winding": 0},
            {"winding": True},
            {"extra": 129},
            {"scale_sq": "0"},
            {"scale_sq": False},
            {"scale_sq": "-1/20"},
            {"mass": "bulk"},
            {"signs": {"a": 2}},
            {"signs": {}},
            {"signs": {"a": True}},
            {"signs": {"a/b": 1}},
            {"scheme": [33, 1, 5]},
            {"extra": -1},
            {"source": {}},
            {"extra_key": ""},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                torus.study(example() | change)

    def test_source(self):
        parent = json.loads((ROOT / "reports/vacuum/scan.json").read_text())
        r = torus.generate(parent, load("scan0"))
        self.assertEqual(r, saved("scan0"))
        for bad in (
            {"scale_sq": "1/39999"},
            {"scheme": [8, 1, 3]},
            {"scheme": [5, 2, 2]},
            {"signs": {"C": 1}},
            {"source": {}},
        ):
            with self.subTest(change=bad), self.assertRaises(ValueError):
                torus.generate(parent, load("scan0") | bad)

    def test_observe(self):
        start = torus.study(example())
        self.assertEqual(torus.observe(start, load("four"))["status"], "dimension")
        self.assertEqual(torus.observe(start, load("short"))["status"], "unresolved")
        self.assertEqual(torus.observe(start, load("over"))["status"], "excess")
        self.assertEqual(start["status"], "embedded")
        for d in ({"signs": {"Y": 1}}, {"extra": 4, "include": False}, {}, {"scheme": [5, 2, 2]}):
            with self.assertRaises(ValueError):
                torus.observe(start, d)

    def test_corruption(self):
        for f in (
            lambda r: r["products"]["masks"]["-1"]["subset"].pop(),
            lambda r: r["kinetic"]["extra"]["shifts"].reverse(),
            lambda r: r["input"].update(include=False),
            lambda r: r.update(status="common"),
            lambda r: r["products"]["integer"].update(kind="odd"),
        ):
            d = torus.study(example())
            f(d)
            with self.assertRaises(ValueError):
                torus.audit(d)
            with self.assertRaises(ValueError):
                torus_lean.certificate(d)

    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/torus.json").read_text())
        z = validate(flow["results"])
        self.assertEqual(saved("controls"), z)
        svg = figure(flow["results"], z)
        self.assertEqual(svg, (OUT / "radii.svg").read_text())
        ElementTree.fromstring(svg)
        for k in PROOFS:
            self.assertEqual(flow["results"][k], saved(k))

    def test_proofs(self):
        for k in PROOFS:
            p = torus_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            p = Path(d) / "out.json"
            e = Path(d) / "out.lean"
            self.assertEqual(
                torus.main([str(EX / "demo.toml"), "--json", str(p), "--emit", str(e)]), 0
            )
            self.assertIn("Окружностей 15", stream.getvalue())
            self.assertEqual(e.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(torus.main(["--audit", str(p)]), 0)
            self.assertEqual(
                torus.main(["--resume", str(OUT / "demo.json"), "--read", str(EX / "four.toml")]), 0
            )
