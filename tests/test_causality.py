import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import causality, causality_lean, commands, workflow
from physics_cas.causality_cone import reduce_axes, violation
from physics_cas.causality_mix import synthesize
from physics_cas.causality_symbol import inertia, negative, pairing, v
from research.causality_checks import LEAN, ROOT, check_split, metric, read

REPORTS = ROOT / "reports/causality"


def saved(key):
    return json.loads((REPORTS / f"{key}.json").read_text())


class Waves(unittest.TestCase):
    def test_gauss(self):
        sys, _ = causality.build(read("gauss"))
        pencil, correction = sys.physical([1, 0])
        self.assertEqual(correction[0], sp.Rational(1, 4))
        self.assertEqual(pencil[0], v**2 - sp.Rational(5, 4))
        self.assertEqual(sys.spectrum([0, 1])["determinant"], "v**2 - v - 1")

    def test_oblique(self):
        data = causality.study(read("hidden"))
        modes = data["modes"]
        for axis in "xyz":
            self.assertLess(sp.Rational(modes[axis]["real"][-1][1]), 1)
        self.assertGreater(sp.Rational(modes["witness"]["real"][-1][0]), 1)
        sys, _ = causality.build(data["input"])
        w = data["cone"]["witness"]
        x = sp.Matrix(list(map(sp.Rational, w["amplitude"])))
        n = list(map(sp.Rational, w["normal"]))
        self.assertEqual(pairing(x, sys.temporal(n, 1)), sp.Rational(w["value"]))

    def test_plane(self):
        result = causality.study(read("plane"))
        self.assertEqual(result["cone"]["status"], "inside")
        self.assertEqual(result["cone"]["planes"][0]["degrees"], [4, 8])
        with self.assertRaises(ValueError):
            causality_lean.certificate(result)

    def test_unresolved(self):
        spec = {
            "dimension": 3,
            "fields": ["a"],
            "density": ["(a1^2+a2^2+a3^2)/2-(a12^2+a13^2+a23^2)/4+a1*a12/8"],
        }
        result = causality.study(spec)["cone"]
        self.assertEqual(len(result["planes"]), 3)
        self.assertEqual(result["status"], "unresolved")

    def test_multiplier_and_nonlinear_point(self):
        data = causality.study(read("coupled"))
        self.assertEqual(data["cone"]["multiplier"]["weights"], [["1", "0"], ["0", "1"]])
        self.assertEqual(data["system"]["hessian"]["0,4"], "1")
        self.assertEqual(data["modes"]["slant"]["real"][-1], ["1", "1", 3])
        flat = causality.study(read("coupled") | {"point": {}})
        self.assertNotIn("0,4", flat["system"]["hessian"])
        self.assertEqual(flat["modes"]["slant"]["real"][-1], ["1", "1", 4])

    def test_axion_invisible(self):
        spec = {
            "dimension": 3,
            "fields": ["a"],
            "density": ["(a1^2+a2^2+a3^2-a12^2-a13^2-a23^2)/2", "7*(a1*a23-a2*a13+a3*a12)"],
            "normals": {"n": ["1/3", "2/3", "2/3"]},
        }
        data = causality.study(spec)
        self.assertEqual(data["cone"]["status"], "inside")
        self.assertEqual(data["cone"]["symmetry"]["boosts"], [1, 2, 3])
        self.assertEqual(data["modes"]["n"]["real"], [["-1", "-1", 2], ["1", "1", 2]])

    def test_ward_cost(self):
        spec = read("aligned")
        data = causality.study(spec)
        self.assertEqual(data["ward"]["slope"], "-4/15")
        self.assertEqual(data["ward"]["cost"], "4/225")
        self.assertEqual(data["cone"]["witness"]["value"], "-64/225")
        self.assertEqual(data["modes"]["witness"]["real"][-2], ["1", "1", 3])
        self.assertEqual(reduce_axes(causality.build(spec)[0])["axes"], [2])
        spec["density"].pop()
        control = causality.study(spec)
        self.assertEqual(control["ward"]["cost"], "0")
        self.assertEqual(control["cone"]["status"], "inside")

    def test_broken_covariance(self):
        spec = read("aligned")
        spec["density"].append("a2^2/10")
        with self.assertRaisesRegex(ValueError, "Лоренца"):
            causality.study(spec)
        with self.assertRaisesRegex(ValueError, "фон"):
            causality.study(read("aligned") | {"point": {"a3": "1"}})

    def test_no_kinetic(self):
        result = causality.study(read("gauss") | {"density": ["(a1^2-a12^2)/2"]})
        self.assertEqual(result["energy"]["electric"]["zero"], 1)
        self.assertEqual(result["cone"]["status"], "energy_failed")
        self.assertFalse(result["modes"])

    def test_complex_spectrum(self):
        result = causality.study(read("gauss") | {"density": ["(a1^2+a2^2+a12^2)/2"]})
        self.assertEqual(result["cone"]["status"], "energy_failed")
        self.assertEqual(result["modes"]["x"]["nonreal"], 2)

    def test_singular_pivot(self):
        M = sp.Matrix([[0, 2, 0], [2, 4, 0], [0, 0, 0]])
        self.assertEqual(pairing(negative(M), M), -1)
        self.assertEqual(inertia(M), {"positive": 1, "negative": 1, "zero": 1})
        self.assertIsNone(negative(M.T * M))

    def test_exact_univariate(self):
        for expr in (0, 1, (v - 2) ** 4 * (v**2 + 1)):
            self.assertIsNone(violation(sp.Poly(expr, v)))
        for expr in (-1, v**3 + 7000, 4 - v**2, (v - 1) * (v - 1 - sp.Rational(1, 10**9))):
            p = sp.Poly(expr, v)
            self.assertLess(p.eval(violation(p)), 0)

    def test_input(self):
        for override in (
            {"fields": ["a", "a"]},
            {"dimension": True},
            {"point": {"a9": "0"}},
            {"density": ["a1/a1"]},
            {"density": ["1.0"]},
            {"normals": {"n": ["1", "1"]}},
            {"normals": {"witness": ["1", "0"]}},
            {"unexpected": True},
        ):
            with self.subTest(override=override), self.assertRaises(ValueError):
                causality.study(read("gauss") | override)


class Geometry(unittest.TestCase):
    def test_metric(self):
        self.assertEqual(metric(), saved("identities")["metric"])
        data = causality.study(read("hayward"))["radial"]
        self.assertEqual(
            [row["status"] for row in data["open_cells"]],
            ["passes", "nonstatic", "nonstatic", "nonstatic", "excluded"],
        )
        self.assertGreater(sp.Rational(data["positive_roots"][-1][0]), sp.Rational(9, 5))

    def test_bound(self):
        data = causality.study(read("hayward"))["radial"]
        row = data["open_cells"][-1]
        r = sp.Rational(row["sample"])
        self.assertEqual(
            sp.Rational(row["angular_squared_at_least"]), 1 + (4 * r**3 - 7) / (4 * r**3 + 2)
        )
        self.assertNotIn("angular_squared_at_least", data["open_cells"][0])
        vacuum = causality.study({"radial": {"lapse": "1-2/r"}})["radial"]
        self.assertNotIn("angular_squared_at_least", vacuum["open_cells"][-1])

    def test_recovered_source(self):
        result = causality.study(read("recover"))["radial"]
        self.assertEqual(result["magnetic_density"], "X*(X - 10)/10")
        self.assertEqual(result["open_cells"][-1]["source"], "magnetic")
        self.assertIn("energy_excluded", [cell.get("source") for cell in result["open_cells"]])
        # Feed the reconstructed local law back through the unrelated component parser at r=1.
        X = "((a12^2+a13^2+a23^2-a1^2-a2^2-a3^2)/2)"
        law = result["magnetic_density"].replace("X", X)
        model = {
            "dimension": 3,
            "fields": ["a"],
            "aligned": True,
            "density": [law],
            "point": {"a23": "1"},
            "normals": {"angular": ["0", "1", "0"]},
        }
        data = causality.study(model)
        self.assertEqual(data["cone"]["status"], "inside")
        self.assertEqual(data["ward"]["flux"], "9/10")
        self.assertEqual(data["ward"]["slope"], "1/5")
        self.assertEqual(data["modes"]["angular"]["determinant"], "(v - 1)*(v + 1)*(9*v**2 - 7)/9")

    def test_rn(self):
        for term in ("", " - r^2/1000"):
            data = causality.study({"radial": {"lapse": read("rn")["radial"]["lapse"] + term}})[
                "radial"
            ]
            self.assertEqual(data["flux"], "1")
            self.assertEqual(data["slope"], "0")
            self.assertTrue(
                all(row["status"] in {"rigid", "nonstatic"} for row in data["open_cells"])
            )

    def test_holes(self):
        data = causality.study({"radial": {"lapse": "(r-1)/(r-1)"}})["radial"]
        self.assertEqual(data["positive_roots"], [["1", "1"]])
        self.assertEqual(len(data["open_cells"]), 2)
        with self.assertRaises(ValueError):
            causality.study({"radial": {"lapse": "0"}})

    def test_boundary(self):
        parent = json.loads((ROOT / "reports/extend/outside.json").read_text())["circle"]
        raw = read("mixed")["mix"]
        split, t = synthesize(parent, raw)
        lo, hi = split.bounds
        self.assertLess(lo, 0)
        self.assertGreater(hi, 0)
        for number in (lo, sp.S.One):
            with self.assertRaises(ValueError):
                synthesize(parent, raw | {"coupling": str(number)})
        self.assertEqual(check_split(parent, saved("mixed")), saved("identities")["mixed"][0])
        other, _ = synthesize(parent, raw | {"coupling": "0"})
        self.assertNotEqual(other.response(t).hessian, split.response(t).hessian)

    def test_mixed(self):
        data = causality.replay(REPORTS / "more.json")
        self.assertEqual(data["modes"]["radial"]["determinant"], "(v - 1)**6*(v + 1)**6")
        self.assertEqual(data["ward"]["slope"], "0")
        self.assertEqual(data["modes"]["slant"]["constraint_zeros"], 8)
        self.assertGreater(sp.Rational(data["ward"]["cost"]), 0)
        self.assertGreater(sp.Rational(data["modes"]["fibre"]["real"][-1][0]), 7)

    def test_observe_and_tamper(self):
        first = saved("mixed")
        self.assertEqual(causality.observe(first, read("more")), saved("more"))
        with self.assertRaises(ValueError):
            causality.observe(first, {"normals": first["input"]["normals"]})
        first["ward"]["cost"] = "0"
        with self.assertRaises(ValueError):
            causality.audit(first)

    def test_workflow(self):
        path = ROOT / "examples/workflow/causality.toml"
        first = workflow.run(path, through="parent")
        result = workflow.run(path, prior=first)
        self.assertEqual(result, json.loads((ROOT / "reports/workflow/causality.json").read_text()))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = Path(tmp) / "test.json"
            self.assertEqual(
                causality.main([str(ROOT / "examples/causality/gauss.toml"), "--json", str(path)]),
                0,
            )
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(causality.main(["--audit", str(path)]), 0)
            self.assertEqual(causality.main(["--replay", str(path)]), 0)

    def test_lean(self):
        for key in LEAN:
            self.assertEqual(
                causality_lean.certificate(saved(key)),
                (ROOT / f"examples/causality/{key}.lean").read_text(),
            )
