"""Exercise structure discovery without presupposing an action or a mass grid."""

import json
import random
import tempfile
import unittest
from itertools import combinations_with_replacement
from pathlib import Path

import sympy as sp

from physics_cas import exchange
from physics_cas.realization import Sample, fields, inertia, realize, residues
from research.structure_checks import CASES, ROOT, controls, experiment

Q = sp.Rational


def run(data):
    return exchange.experiment(data).report["structure"]


def scalar(samples, **options):
    return {
        "channels": ["mass"],
        "structure": {"samples": [[str(i), str(x)] for i, x in enumerate(samples, 1)], **options},
    }


def test_at(z):
    return {"z": str(z), "left": ["1"], "right": ["1"]}


class StructureTests(unittest.TestCase):
    def test_replay(self):
        reports = {}
        for name in CASES:
            source = ROOT / f"reports/structure/{name}.json"
            saved = exchange.replay(source)
            self.assertEqual(
                saved.certificate(), (ROOT / f"examples/structure/{name}.lean").read_text()
            )
            self.assertEqual(saved.report["input"], experiment(name))
            reports[name] = saved.report
        check = controls(reports)
        self.assertEqual(check, json.loads((ROOT / "reports/structure/controls.json").read_text()))
        self.assertEqual([len(c["withheld"]) for c in check["transfer"]], [6, 6])

    def test_tampering(self):
        report = exchange.experiment(experiment("nonlocal")).report
        report["structure"]["tests"][0]["excludes_cap"] = False
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "bad.json"
            path.write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(path)

    def test_same_mass_opposite_sign(self):
        r = run(experiment("gravity"))
        self.assertTrue(r["minimal_kernel_identified"])
        self.assertEqual(r["pencil"]["characteristic"], ["1", "-5", "4", "0", "0"])
        self.assertEqual(
            residues(r["action"]["fields"]),
            {0: sp.diag(1, -1), 1: sp.diag(Q(1, 3), 0), 4: sp.diag(Q(-4, 3), 0)},
        )
        self.assertTrue(r["tests"][0]["witness_matches"])

    def test_pure_cross_terms(self):
        a = sp.Matrix([[0, 3, 0], [3, 0, 0], [0, 0, 0]])
        self.assertEqual(residues(fields({Q(5, 7): a})), {Q(5, 7): a})
        self.assertEqual(sorted(sp.sign(d) for _, d in inertia(a)), [-1, 1])
        rows = [Sample(Q(i), a / (i + Q(5, 7)), sp.zeros(3)) for i in (1, 4)]
        r, poles, _ = realize(rows, -1)
        self.assertTrue(r["minimal_kernel_identified"])
        self.assertEqual(poles, {Q(5, 7): a})

    def test_full_contact(self):
        for d in (0, 1, 2):
            samples = [3 * x**d - Q(2, 2 * x + 7) for x in range(1, d + 4)]
            result = run(scalar(samples, degree=d))
            self.assertTrue(result["minimal_kernel_identified"])
            self.assertEqual(result["action"]["contact"][-1], [["3"]])
            self.assertEqual(residues(result["action"]["fields"]), {Q(7, 2): sp.Matrix([[-1]])})

    def test_zero_and_contact_only(self):
        for values, d in [([0, 0, 0], -1), ([3, 3, 3], 0), ([0, 2, 4, 6], 1)]:
            r = run(scalar(values, degree=d))
            self.assertEqual(r["action"]["fields"], [])
            self.assertTrue(r["minimal_kernel_identified"])

    def test_unresolved_spectra(self):
        for values, issue in [
            ([Q(1, 2 * i - 1) for i in range(1, 5)], "NEGATIVE_MASS_SQUARED"),
            ([Q(1, (i + 1) ** 2) for i in range(1, 5)], "DEFECTIVE_PENCIL"),
            ([Q(2 * i + 4, i * i + 4 * i + 2) for i in range(1, 5)], "NON_RATIONAL_SPECTRUM"),
            ([1, 1], "INCONSISTENT_RECONSTRUCTION"),
        ]:
            r = run(scalar(values))
            self.assertEqual(r["pencil"]["issue"], issue)
            self.assertFalse(r["minimal_kernel_identified"])
            self.assertEqual(r["action"]["origin"], "INTERPOLATION")

    def test_mixed_continuum_error_bound(self):
        a = experiment("hidden")
        a["structure"]["errors"] = [["1/10^10"] * 3 for _ in range(6)]
        r = run(a)
        self.assertEqual((r["lower"]["positive"], r["lower"]["negative"]), (2, 1))
        self.assertFalse(r["minimal_kernel_identified"])
        a["structure"]["errors"] = [["10"] * 3 for _ in range(6)]
        r = run(a)
        self.assertEqual((r["lower"]["positive"], r["lower"]["negative"]), (0, 0))
        self.assertEqual(r["status"], "BOUNDED")

    def test_hidden_withheld_values_cannot_select_a_model(self):
        data = experiment("nonlocal")
        reference = run(data)
        data["structure"]["tests"][0]["expected"] = "-99"
        wrong = run(data)
        data["structure"]["tests"] = []
        train = run(data)
        self.assertTrue(reference["dressing"]["models"][0]["tests"][0]["matches"])
        self.assertFalse(wrong["dressing"]["models"][0]["tests"][0]["matches"])
        for r in (reference, wrong):
            r["tests"] = []
            for model in r["dressing"]["models"]:
                model["tests"] = []
            self.assertEqual(r, train)

    def test_signed_difference_and_reordered_input(self):
        data = experiment("nonlocal")
        ref = run(data)
        for k in ("samples", "errors"):
            data["structure"][k].reverse()
        self.assertEqual(ref, run(data))
        data["structure"]["tests"][0]["right"] = ["-1"]
        r = run(data)
        t = r["tests"][0]
        self.assertGreater(Q(t["envelope"][0]), 0)
        self.assertLess(Q(t["single_dressed_pole"]["interval"][1]), 0)
        self.assertEqual(r["dressing"]["models"][0]["tests"][0]["prediction"], "-1/524288")

    def test_dressed_matrix_with_two_poles(self):
        data = {
            "channels": ["x", "y"],
            "structure": {
                "samples": [],
                "tests": [
                    {"z": str(v), "left": ["2", "1"], "right": ["1", "-1"]} for v in (1, "1/2", 80)
                ],
            },
        }
        for z in range(2, 9):
            f = Q(2, 3) ** (z - 2) * (sp.ones(2) / (z + Q(5, 3)) - sp.diag(0, 2) / (z + 7))
            data["structure"]["samples"].append(
                [str(z), *(str(f[i, j]) for i, j in combinations_with_replacement(range(2), 2))]
            )
        r = run(data)
        (m,) = r["dressing"]["models"]
        self.assertEqual(m["ratio"], "2/3")
        self.assertEqual(m["tests"][0]["prediction"], "3/8")
        self.assertTrue(all(t["status"] == "OUTSIDE_GRID" for t in m["tests"][1:]))

    def test_signed_moments_random_masses(self):
        rng = random.Random(17)
        for rep in range(18):
            n = rep % 3 + 1
            q = 1 + rep % 4
            d = rep % 4 - 1
            masses = sorted(Q(i, 11) for i in rng.sample(range(60), n))
            vectors = [sp.Matrix([1] + [rng.randint(-4, 4) for _ in range(q - 1)]) for _ in masses]
            target = {
                m: (-1) ** (i + rep) * v * v.T
                for i, (m, v) in enumerate(zip(masses, vectors, strict=True))
            }
            data = []
            for i in range(1, 2 * n + d + 2):
                x = Q(i * i, 7)
                y = sum((a / (x + m) for m, a in target.items()), sp.zeros(q))
                if d >= 0:
                    y += sp.eye(q) * x**d
                data.append(Sample(x, y, sp.zeros(q)))
            r, poles, _ = realize(data, d)
            self.assertTrue(r["minimal_kernel_identified"])
            self.assertEqual(poles, target)

    def test_adversarial_corners(self):
        r = run(experiment("nonlocal"))
        self.assertFalse(r["minimal_kernel_identified"])
        self.assertEqual(r["lower"]["distinct_poles"], 6)
        self.assertEqual(r["dressing"]["minors"][0]["roots"], ["8", "32/3"])
        self.assertEqual(len(r["dressing"]["models"]), 1)
        self.assertLess(Q(r["tests"][0]["envelope"][1]), 0)

    def test_input_validation(self):
        for spec in (
            {"samples": [["1", "1"], ["1", "2"]]},
            {"degree": True},
            {"degree": 3},
            {"masses": ["1"]},
            {"errors": [["0"]]},
            {"errors": [["0"], ["-1"]]},
            {"tests": [test_at(2)]},
            {"tests": [test_at(0)]},
            {"tests": [{"left": ["1"]}]},
            {"tests": [dict(test_at(3), error="1")]},
            {"tests": [dict(test_at(3), expected="0", error="-1")]},
            {"tests": [dict(test_at(3), right=["1", "2"])]},
        ):
            data = scalar([1, 2])
            data["structure"].update(spec)
            with self.subTest(spec=spec), self.assertRaises(ValueError):
                run(data)
        for y in ("1/0", "__import__('os')", True, "-1.2.0"):
            data = scalar([1, 2])
            data["structure"]["samples"][0][1] = y
            with self.assertRaises(ValueError):
                run(data)
