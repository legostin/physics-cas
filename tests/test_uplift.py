import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import commands, uplift, uplift_lean, workflow
from physics_cas.uplift_cone import exterior
from physics_cas.uplift_geometry import verify_chart
from physics_cas.uplift_search import analyze
from physics_cas.uplift_system import linear, matrix, polarizations, read, vector
from research.uplift_checks import general_fields
from research.uplift_checks import read as example
from research.uplift_jets import check_dimension

ROOT = Path(__file__).resolve().parents[1]


class Uplift(unittest.TestCase):
    def test_minimal(self):
        d = uplift.study({"fields": 1})["reduction"]
        self.assertEqual(d["forms"], [["0", "1"]])
        self.assertEqual(
            d["action"], {"kinetic": [["3"]], "chern": {"C_1_1_1": "-3"}, "minors": ["3"]}
        )
        self.assertEqual(d["design"]["lower_bound"], 1)

    def test_kinetic_only(self):
        d = uplift.study({"fields": 1, "twist": ["0", "0"], "chern": False})["reduction"]
        self.assertEqual(d["action"]["kinetic"], [["2", "0"], ["0", "2"]])
        self.assertEqual(d["action"]["chern"], {})

    def test_below_unit(self):
        report = uplift.study({"fields": 2, "twist": ["1/2", "-1/3", "1/2", "-1/4"]})
        self.assertEqual(report["reduction"]["parent_fields"], 4)
        self.assertEqual(general_fields(report)["gauge"], 4)

    def test_over_unit_or_degenerate(self):
        for spec in [example("ghost"), {"fields": 1, "forms": [["1", "0"], ["0", "1"]]}]:
            report = uplift.study(spec)
            d = report["reduction"]
            self.assertEqual(d["reason"], "kinetic")
            self.assertTrue(any(sp.Rational(x) <= 0 for x in d["formal"]["minors"]))
            self.assertIn("≤ 0", uplift_lean.certificate(report))

    def test_change_of_basis(self):
        spec = {
            "fields": 2,
            "forms": [["0", "2", "1", "0"], ["0", "1", "1", "0"], ["0", "-1", "0", "1"]],
        }
        report = uplift.study(spec)
        self.assertEqual(general_fields(report)["components"], 12)
        inverse = sp.Matrix([[1, -1, 0], [-1, 2, 0], [1, -1, 1]])
        expected = inverse.T * sp.diag(3, 2, 2) * inverse
        self.assertEqual(
            report["reduction"]["action"]["kinetic"],
            [list(map(str, row)) for row in expected.tolist()],
        )

    def test_wrong_field_space(self):
        for spec in (
            example("pure"),
            example("without"),
            {"fields": 1, "forms": [["1", "0"]]},
            {"fields": 2, "forms": [["0", "1", "0", "0"], ["0", "0", "1", "0"]]},
        ):
            d, r, _, _ = analyze(spec)
            a = matrix(r.system(polarizations(r.n)))
            v = sp.zeros(1, a.rows)
            for i, val in d["contradiction"].items():
                v[int(i)] = sp.Rational(val)
            self.assertEqual(v * a, sp.eye(a.cols)[-1, :])

    def test_design(self):
        for n, count in enumerate((1, 4, 8, 13), 1):
            d, r, answer, _ = analyze({"fields": n})
            plan = d["design"]
            m = 2 * n - 1
            self.assertEqual(r.m, m)
            self.assertTrue(plan["minimal"])
            self.assertEqual(plan["rank"], m * (m + 1) * (m + 5) // 6)
            self.assertEqual(len(plan["added"]), count)
            if n == 2:
                self.assertEqual(plan["minor"]["determinant"], "-1321205760000")
                points = [vector(p, 4) for p in plan["added"]]
                self.assertEqual(linear(r.system(points)), (answer, []))
                self.assertTrue(linear(r.system(points[:-1]))[1])

    def test_underdetermined_train(self):
        d = uplift.study(example("electric"))["reduction"]
        self.assertEqual(d["design"]["initial_rank"], 10)
        self.assertEqual(d["design"]["lower_bound"], 2)
        self.assertEqual(d["competitor"]["difference"], {"gauge_3": "-4"})
        train = example("electric")["train"] + d["design"]["added"]
        complete = uplift.study({"fields": 2, "train": train})["reduction"]
        self.assertNotIn("competitor", complete)
        self.assertEqual(complete["design"]["added"], [])

    def test_restricted_menu(self):
        d = uplift.study({"fields": 1, "menu": [["1", "0"], ["0", "1"]]})["reduction"]
        self.assertFalse(d["design"]["complete"])
        self.assertEqual(d["design"]["rank"], 1)
        u = uplift.study({"fields": 1, "menu": [["1", "0"], ["1", "1"]]})["reduction"]
        self.assertEqual(u["design"]["added"], [["1", "1"]])

    def test_symbolic_charge_control(self):
        initial = uplift.study(example("electric"))
        r = uplift.observe(initial, example("symbolic"))
        self.assertEqual(r["chart"]["residuals"], {})
        self.assertEqual(r["chart"]["competitor"], {"H3_vrzp": "2*E2*P2/r**2"})
        self.assertNotIn("chart", initial)
        with self.assertRaises(ValueError):
            uplift.observe(r, example("symbolic"))

    def test_rotated_charge(self):
        d, r, answer, _ = analyze(example("rotated"))
        self.assertEqual(len(d["action"]["chern"]), 10)
        chart = verify_chart(r, answer, point=vector(["2", "-1", "3", "4"], 4))
        self.assertEqual(chart["residuals"], {})
        wrong = (answer[0] + 1,) + answer[1:]
        with self.assertRaisesRegex(ValueError, "пяти измерениях"):
            verify_chart(r, wrong, point=vector(["2", "-1", "3", "4"], 4))

    def test_threshold(self):
        q = sp.Rational(21, 20)
        for delta, expected in [(0, "circle_witness"), (1, "circle_witness"), (-1, "no_torus")]:
            k = q / 16 + sp.Rational(delta, 10**40)
            d = exterior(q, k)
            self.assertEqual(d["status"], expected)
            if delta < 0:
                x = sp.Rational(d["point"])
                self.assertTrue(0 < x < sp.S.Half and q * x**4 < k < x * x - 2 * x**3 + q * x**4)

    def test_reject_extremal(self):
        for q, k in [
            (1, 0),
            (1, sp.Rational(1, 16)),
            (1, 1),
            (sp.Rational(9, 8), sp.Rational(2, 27)),
        ]:
            with self.assertRaises(ValueError):
                exterior(sp.Rational(q), sp.Rational(k))

    def test_curvature(self):
        self.assertEqual(check_dimension(1)["jets"], 70)
        r = uplift.study(example("boundary"))
        self.assertEqual(r["cone"]["weights"], ["1/2"] * 3)
        self.assertEqual(r["circle"]["saturating_h_squared"], "4*q")
        self.assertEqual(r["patches"]["given"]["boundary"], "equal")
        r["cone"]["weights"][0] = "0"
        with self.assertRaises(ValueError):
            uplift.audit(r)

    def test_export(self):
        parent = json.loads((ROOT / "reports/channels/cross.json").read_text())
        step = {"name": "result", "export": "old", "via": "uplift"}
        report = workflow.submit(step, {"old": parent})
        self.assertEqual(report["patches"]["left"]["status"], "circle_witness")
        self.assertEqual(report["patches"]["right"]["point"], "1/4")
        with self.assertRaises(ValueError):
            workflow.submit(step | {"data": {}}, {"old": parent})

    def test_validation(self):
        for spec in [
            {},
            {"fields": 5},
            {"fields": True},
            {"fields": 1, "test": {"symbolic": 1}},
            {"fields": 1, "twist": ["1.2"]},
            {"fields": 1, "chern": 0},
            {"fields": 1, "forms": [["1", "0"], ["2", "0"]]},
            {"fields": 1, "menu": [["0", "0"]]},
            {"fields": 1, "train": [["1", "1"], ["1", "1"]]},
            {"fields": 1, "twist": ["1/0", "0"]},
            {"fields": 1, "lambda4": "1"},
            {"fields": 1, "twist": ["a", "b"]},
            {"fields": 1, "test": {"point": ["0"]}},
        ]:
            with self.subTest(spec=spec), self.assertRaises(ValueError):
                uplift.study(spec)

    def test_cli_and_audit(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            source = ROOT / "examples/uplift/minimal.toml"
            dest = Path(tmp) / "result.json"
            updated = Path(tmp) / "test.json"
            self.assertEqual(uplift.main([str(source), "--json", str(dest)]), 0)
            self.assertTrue(commands.replay_one(dest)["ok"])
            self.assertEqual(
                uplift.main(
                    [
                        "--resume",
                        str(dest),
                        "--read",
                        str(source.with_name("symbolic.toml")),
                        "--json",
                        str(updated),
                    ]
                ),
                0,
            )
            self.assertEqual(uplift.replay(updated)["chart"]["independent_components"], 20)
            data = json.loads(dest.read_text())
            data["reduction"]["design"]["minor"]["determinant"] = "0"
            dest.write_text(json.dumps(data))
            self.assertFalse(commands.replay_one(dest)["ok"])

    def test_polarization(self):
        for n in range(1, 5):
            r, _ = read({"fields": n})
            self.assertEqual(len(polarizations(n)), n * (2 * n + 1))
            self.assertEqual(r.m, 2 * n - 1)
