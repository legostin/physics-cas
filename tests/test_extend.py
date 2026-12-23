import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import commands, extend, extend_lean, workflow
from physics_cas.extend_circle import interior_twist
from physics_cas.extend_polynomial import fit
from physics_cas.extend_tensor import geometry, hessian
from physics_cas.uplift_system import matrix
from research.extend_checks import ROOT, prediction, read, sequence


class Density(unittest.TestCase):
    def test_free_direction(self):
        r = extend.study(read("scalars"))["extension"]
        self.assertEqual(r["rank"], 5)
        self.assertEqual(r["minimum_degree"], 2)
        self.assertEqual(r["kernel"], ["(chi - phi)**2"])
        self.assertEqual(
            r["probes"],
            [{"path": 0, "parameter": "1", "wrt": ["phi", "phi"], "base": "0", "weights": ["2"]}],
        )

    def test_observation_and_incompatibility(self):
        initial = extend.study(read("scalars"))
        mass = extend.observe(initial, read("mass"))
        self.assertEqual(mass["extension"]["status"], "unique")
        run = fit(mass["input"])
        potential = run.density(run.particular)
        self.assertEqual(sp.hessian(potential, run.variables).eigenvals(), {1: 1, 5: 1})
        wrong = extend.observe(mass, read("wrong"))
        self.assertEqual(wrong["extension"]["status"], "excluded")
        self.assertEqual(len(initial["input"]["paths"]), 1)
        self.check_contradiction(wrong)

    def check_contradiction(self, r):
        run = fit(r["input"])
        w = r["extension"]["conflict"]
        row = sp.Matrix([[sp.Rational(w.get(q.kind, 0)) for q in run.rows]])
        self.assertEqual(row * matrix(run.rows), sp.eye(len(run.terms) + 1)[-1, :])

    def test_even_density(self):
        r = extend.study(read("even"))
        self.check_contradiction(r)
        self.assertEqual(len(r["extension"]["terms"]), 6)
        self.assertEqual(extend.study(read("even") | {"even": []})["extension"]["rank"], 14)

    def test_intersection(self):
        r = extend.study(read("axes"))["extension"]
        self.assertEqual(r["kernel"], ["a**2*b**2"])
        self.assertEqual(r["probes"][0]["wrt"], ["a", "a"])
        self.assertEqual(
            extend.study(read("axes") | {"degree": 3})["extension"]["status"], "unique"
        )

    def test_second_order_path(self):
        spec = read("scalars")
        spec["paths"][0]["data"].extend(
            [["1", "phi", "phi"], ["0", "phi", "chi"], ["1", "chi", "chi"]]
        )
        r = extend.study(spec | {"degree": 3})["extension"]
        self.assertEqual(len(r["kernel"]), 1)
        self.assertEqual(len(r["probes"][0]["wrt"]), 3)

    def test_guards_and_poles(self):
        spec = {
            "variables": ["x", "b"],
            "degree": 2,
            "parameter": "t",
            "paths": [{"at": ["(t-1)/(t-1)", "1/(t-2)"], "data": [["1/(t-2)^2"]]}],
        }
        r = extend.study(spec)["extension"]
        self.assertEqual(set(r["nonzero"][0]), {"t - 1", "t - 2"})
        self.assertTrue(all(int(p["parameter"]) >= 3 for p in r["probes"]))

    def test_many_free_directions(self):
        spec = {
            "variables": ["x", "y", "z"],
            "parameter": "s",
            "degree": 3,
            "paths": [{"at": ["s^2", "s", "1"], "data": [["0"], ["0", "x"]]}],
        }
        r = extend.study(spec)["extension"]
        W = sp.Matrix([list(map(sp.Rational, row["weights"])) for row in r["probes"]])
        self.assertEqual(W.rank(), len(r["kernel"]))
        self.assertEqual(W.rows, W.cols)
        run = fit(spec)
        for p in r["probes"]:
            wrt = tuple(map(sp.Symbol, p["wrt"]))
            for v, expected in zip(run.kernel, p["weights"], strict=True):
                expr = run.on(run.paths[p["path"]], run.density(v), wrt)
                self.assertEqual(
                    expr.subs(run.parameter, int(p["parameter"])), sp.Rational(expected)
                )

    def test_constant_case(self):
        spec = {
            "variables": ["x"],
            "parameter": "s",
            "degree": 0,
            "paths": [{"at": ["s"], "data": [["0", "x"]]}],
        }
        r = extend.study(spec)
        self.assertEqual(r["extension"]["kernel"], ["1"])
        self.assertEqual(r["extension"]["probes"][0]["wrt"], [])
        self.assertIn("Generated.constraints", extend_lean.certificate(r))

    def test_guards(self):
        standard = read("scalars")
        for change in (
            {"degree": False},
            {"degree": 21},
            {"parameter": "phi"},
            {"even": ["w"]},
            {"variables": ["q", "q"]},
            {"paths": []},
            {"paths": [{"at": ["s", "0"], "data": [["1", "h"]]}]},
            {"paths": [{"at": ["1/(s-s)", "0"], "data": [["0"]]}]},
            {"paths": [{"at": ["s", "cos(s)"], "data": [["0"]]}]},
            {"paths": [{"at": ["s", "1"], "data": [["phi"]]}]},
        ):
            with self.subTest(case=change), self.assertRaises(ValueError):
                extend.study(standard | change)

    def test_lifecycle(self):
        source = ROOT / "examples/extend/scalars.toml"
        with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()):
            first = Path(folder) / "first.json"
            last = Path(folder) / "last.json"
            self.assertEqual(extend.main([str(source), "--json", str(first)]), 0)
            self.assertEqual(
                extend.main(
                    [
                        "--resume",
                        str(first),
                        "--read",
                        str(source.with_name("mass.toml")),
                        "--json",
                        str(last),
                    ]
                ),
                0,
            )
            self.assertTrue(commands.replay_one(last)["ok"])
            r = json.loads(first.read_text())
            r["extension"]["probes"][0]["weights"][0] = "3"
            first.write_text(json.dumps(r))
            self.assertFalse(commands.replay_one(first)["ok"])


class Dynamics(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = extend.study(read("outside"))

    def test_twist_and_charges(self):
        r = self.source["circle"]
        self.assertEqual(
            r["search"],
            {
                "trials": 361,
                "angular": 296,
                "electric": 34,
                "magnetic": 1,
                "admitted": [["7/5", "1/5"]],
            },
        )
        self.assertEqual(r["parameters"]["d"], "14")
        self.assertEqual(r["parameters"]["chern"], "-49/5")
        self.assertEqual(r["family"]["rank"], 14)
        self.assertEqual(r["status"], "superluminal")
        self.assertEqual(r["selection"], "grid")

    def test_continuous_fallback(self):
        spec = read("outside")
        spec["circle"]["denominator"] = 1
        r = extend.study(spec)["circle"]
        self.assertEqual(r["search"]["admitted"], [])
        self.assertEqual(r["selection"], "dyadic")
        self.assertEqual(r["status"], "superluminal")
        self.assertIsNone(interior_twist(sp.Integer(1), sp.Integer(4)))

    def test_matter_exclusion(self):
        r = extend.study(read("edge"))["circle"]
        self.assertEqual(r["patch"]["status"], "circle_witness")
        self.assertEqual(r["status"], "matter_excluded")
        self.assertLess(sp.Rational(r["interval"]["margin"][1]), 0)

    def test_geometric_exclusion(self):
        spec = {"circle": {"q": "1", "lambda": "1/32", "x": "1/4", "denominator": 4}}
        report = extend.study(spec)
        self.assertEqual(report["circle"]["status"], "geometry_excluded")
        with self.assertRaises(ValueError):
            extend.observe(report, read("new"))

    def test_symbolic_tensor_and_hessian(self):
        self.assertEqual(geometry()["einstein"], 15)
        self.assertEqual(geometry()["gauge"], 5)
        r = hessian()
        self.assertEqual(r["entries"]["3,3"], "D/e")
        self.assertEqual(r["entries"]["6,6"], "-D/e")
        self.assertEqual(r["entries"]["8,8"], "-H/b")
        self.assertEqual(len(r["entries"]), 13)
        self.assertEqual(len(prediction(self.source["circle"])), 2)

    def test_speed(self):
        r = self.source["circle"]
        v, w = [sp.Rational(row["fibre_speed_squared"]) for row in r["actions"]]
        self.assertEqual(v, sp.Rational(5728657275, 188278957))
        self.assertGreater(v, 8)
        self.assertEqual(w, 2 * v)
        for row in r["actions"]:
            self.assertGreater(sp.Rational(row["min_stiffness_bound"]), 0)
        self.assertEqual(r["even_quartic"]["status"], "excluded")

    def test_sharpness(self):
        vals = [sp.Rational(sequence(10**i)["speed_squared"]) for i in (2, 4, 6)]
        self.assertTrue(vals[0] > vals[1] > vals[2] > 8)
        self.assertLess(vals[-1], sp.Rational(8001, 1000))

    def test_transfer(self):
        r = extend.observe(self.source, read("new"))
        self.assertEqual(r["circle"], self.source["circle"])
        good, bad = r["transfer"]
        self.assertEqual(good["status"], "positive_superluminal")
        self.assertEqual(good["interval"]["horizons"], [["5/8", "5/8"], ["13/20", "13/20"]])
        self.assertEqual(bad["status"], "electric_failure")
        self.assertEqual(bad["geometry"], "circle_witness")
        self.assertLess(sp.Rational(bad["electric"]), 0)
        with self.assertRaises(ValueError):
            extend.observe(r, read("new"))

    def test_domain(self):
        for key, value in [
            ("x", "0"),
            ("x", "7/10"),
            ("denominator", True),
            ("denominator", 13),
            ("q", 1),
        ]:
            spec = read("outside")
            spec["circle"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                extend.study(spec)

    def test_workflow(self):
        root = json.loads((ROOT / "reports/uplift/contrast.json").read_text())
        step = {"name": "left", "via": "extend", "export": "prior", "data": read("twist")}
        r = workflow.submit(step, {"prior": root})
        self.assertEqual(r["circle"], self.source["circle"])
        with self.assertRaises(ValueError):
            workflow.submit(step | {"data": read("twist") | {"patch": "fake"}}, {"prior": root})
