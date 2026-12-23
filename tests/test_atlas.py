import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import atlas, atlas_lean, commands, workflow
from physics_cas.atlas_completion import bound, omega, purify, realify
from physics_cas.atlas_fit import fit, variables
from physics_cas.atlas_scan import invariants
from physics_cas.causality_symbol import negative, pairing
from physics_cas.uplift_system import matrix
from research.atlas_checks import LEAN, ROOT, invariant_example, read, wedge

REPORTS = ROOT / "reports/atlas"


def saved(name):
    return json.loads((REPORTS / f"{name}.json").read_text())


class Calibration(unittest.TestCase):
    def test_suggestions(self):
        initial = saved("first")
        self.assertEqual(atlas.audit(initial)["law"]["rank"], 3)
        self.assertEqual(len(initial["law"]["kernel"]), 3)
        nxt = initial["law"]["next_charges"]
        self.assertEqual(nxt, [read("complete")["train"][k]["charges"] for k in ("both", "second")])
        for key, item in read("complete")["train"].items():
            data = atlas.observe(initial, {"train": {key: item}})
            self.assertEqual(len(data["law"]["next_charges"]), 1)
        result = atlas.observe(initial, read("complete"))
        self.assertEqual(
            result["law"]["coefficients"], ["0", "1/2", "1/2", "-1/40", "1/40", "-1/40"]
        )

    def test_top_degree(self):
        spec = {
            "fields": 1,
            "basis": "even",
            "degree": 4,
            "train": {"start": {"charges": ["1", "0"], "lapse": "1+1/(4*r^2)"}},
        }
        initial = atlas.study(spec)
        new = {}
        for k, (a, b) in enumerate(initial["law"]["next_charges"]):
            val = int(a) ** 2 + int(b) ** 2
            new[f"sample{k}"] = {"charges": [a, b], "lapse": f"1+{val}/(4*r^2)"}
        self.assertEqual(len(new), 4)
        law = atlas.observe(initial, {"train": new})["law"]
        self.assertEqual(law["rank"], 9)
        self.assertEqual(law["energy"], "(b1**2 + d1**2)/2")

    def test_degree_limit(self):
        spec = {
            "fields": 1,
            "basis": "norms",
            "degree": 2,
            "train": {"first": {"charges": ["1", "0"], "lapse": "1+1/(4*r^2)-1/(400*r^6)"}},
        }
        self.assertEqual(atlas.study(spec)["law"]["status"], "excluded")
        self.assertEqual(atlas.study(spec | {"degree": 4})["law"]["status"], "common")

    def test_conflict(self):
        bad = atlas.observe(saved("first"), read("wrong"))
        run, _ = fit(variables(2), bad["input"])
        weights = bad["law"]["conflict"]
        w = sp.Matrix([sp.Rational(weights.get(r.kind, "0")) for r in run.equations])
        self.assertEqual(w.T * matrix(run.equations), sp.eye(len(run.features) + 1)[-1, :])

    def test_scaling(self):
        data = atlas.study(read("incompatible"))["law"]
        self.assertEqual(data["status"], "incompatible")
        self.assertEqual(set(data["defects"]), {"M"})
        other = atlas.study({"fields": 1, "lapse": ["1-2*M/r+g1^2/r^3"]})["law"]
        self.assertEqual(set(other["defects"]), {"r"})
        self.assertEqual(
            atlas.study({"fields": 1, "lapse": ["1-(M+g1)/r+g1^2/r^2"]})["law"]["status"], "common"
        )

    def test_even_branch(self):
        law = atlas.study({"fields": 1, "energy": ["b1*d1+d1^3"]})["law"]
        self.assertEqual(law["status"], "reversal_failed")

    def test_holdout(self):
        src = saved("inferred")
        result = atlas.observe(src, read("test"))
        self.assertEqual(result["law"], src["law"])
        self.assertEqual(result["tests"]["new"]["residual"], "0")
        self.assertEqual(result["tests"]["changed"]["residual"], "1/(20*r**8)")
        self.assertNotIn("tests", src)
        for extra in (read("test"), read("wrong"), {"points": {}}, {"basis": "even"}):
            with self.assertRaises(ValueError):
                atlas.observe(result, extra)

    def test_predict(self):
        data = atlas.predict(saved("inferred"), read("predict"))
        self.assertEqual(data["radial"]["flux"], "3*(10*r**4 - 1)/(10*r**4)")
        with self.assertRaises(ValueError):
            atlas.predict(saved("first"), read("predict"))

    def test_bad_inputs(self):
        bad = [
            {"fields": True},
            {"unknown": 1},
            {"energy": ["r"]},
            {"points": {"a": {"state": ["0", "0"]}}},
            {"points": {"a": {"state": ["0", "1"], "cap": "0"}}},
            {"paths": {"a": {"interval": ["1", "0"], "state": ["t", "0"]}}},
        ]
        for change in bad:
            with self.subTest(change=change), self.assertRaises(ValueError):
                atlas.study(read("one") | change)

    def test_unresolved(self):
        with self.assertRaises(ValueError):
            atlas.observe(saved("first"), read("test"))


class Completion(unittest.TestCase):
    def test_singular_schur(self):
        sys = bound(sp.Matrix([1, 0, 0, 0]), sp.Matrix([1, 0, 0, 0]), sp.eye(4))
        data, candidates = sys.solve(sp.S.One)
        self.assertTrue(data["unique_even"])
        self.assertEqual(candidates, [sp.eye(4)])
        self.assertEqual(sys.solve(sp.Rational(99, 100))[0]["status"], "excluded")

    def test_exact_rank_drop(self):
        J = omega(3)
        V = sp.diag(2, 3, 1, 4, 5, 1)
        pure, log = purify(V, J)
        self.assertEqual(len(log), 2)
        self.assertIsNone(negative(V - pure))
        self.assertEqual(pure * J * pure, J)
        self.assertEqual(realify(pure, J).rank(), 6)
        self.assertNotEqual(pure, purify(V, J, True)[0])

    def test_mixed_dyon(self):
        x = sp.Matrix([1, 2, -1, 3])
        p = sp.Matrix([3, 1, 2, 1])
        R = sp.Matrix([[2, -1, 0, 2], [1, 0, -2, 1], [1, 1, 2, 3], [2, -1, 2, 0]])
        G = (R.T * R + sp.eye(4)) / 100
        system = bound(x, p, G)
        lo, hi = map(sp.Rational, system.polynomial()["largest"])
        self.assertLess(lo, hi)
        no, _ = system.solve(lo)
        w = sp.Matrix(list(map(sp.Rational, no["direction"])))
        self.assertEqual(pairing(w, system.at(lo)), sp.Rational(no["value"]))
        self.assertLess(sp.Rational(no["value"]), 0)
        _, solutions = system.solve(hi)
        self.assertTrue(solutions)
        for A in solutions:
            self.assertEqual(A * x, p)
            self.assertEqual(A * omega(2) * A, omega(2))
            self.assertIsNone(negative(hi * A - G))
        for t in (lo, hi):
            _, cert = invariants(x, p, G, t)
            self.assertEqual(all(c >= 0 for c in cert), t == hi)

    def test_basis_invariance(self):
        x = sp.Matrix([1, 0, -1, 2])
        p = sp.Matrix([2, 0, 1, 1])
        G = sp.diag(3, 7, 11, 2)
        R = sp.eye(4)
        R[:2, 2:] = sp.Matrix([[3, -2], [-2, 5]])
        self.assertEqual(R.T * omega(2) * R, omega(2))
        self.assertEqual(
            bound(x, p, G).polynomial(), bound(R.inv() * x, R.T * p, R.T * G * R).polynomial()
        )

    def test_four_fields(self):
        x = sp.Matrix([2, 0, 3, 0, 1, -1, 0, 2])
        data = bound(x, x, sp.eye(8) * sp.S.Half)
        self.assertEqual(data.polynomial()["largest"], ["1/2", "1/2"])
        self.assertEqual(data.solve(sp.S.Half)[1], [sp.eye(8)])
        self.assertFalse(data.solve(sp.S.One)[0]["unique_even"])

    def test_causal_alternatives(self):
        data = atlas.study(read("spectrum"))["points"]
        self.assertFalse(data["fixed"]["test"]["unique_even"])
        self.assertTrue(data["tight"]["test"]["unique_even"])
        self.assertEqual(data["too_low"]["status"], "excluded")
        self.assertEqual(data["fixed"]["minimum_squared"]["largest"], ["9/10", "9/10"])
        fast = invariant_example(sp.Rational(9, 10))
        slow = invariant_example(sp.S.One)
        self.assertEqual(fast["cone"]["status"], "inside")
        self.assertEqual(slow["cone"]["status"], "inside")
        self.assertNotEqual(
            fast["modes"]["angle"]["determinant"], slow["modes"]["angle"]["determinant"]
        )

    def test_one_field(self):
        data = atlas.study(read("one"))
        point = data["points"]["regular"]
        self.assertEqual(point["minimum_squared"]["largest"], ["1", "1"])
        self.assertEqual(point["admitted"], 1)
        self.assertEqual(point["responses"][0]["angular"], "(v - 1)*(v + 1)*(8*v**2 - 3)/8")
        self.assertEqual(data["points"]["edge"]["status"], "energy_excluded")

    def test_interval(self):
        data = atlas.replay(REPORTS / "optics.json")
        self.assertEqual(data["paths"]["radius"]["points"][0]["status"], "zero_field")
        ratio = data["paths"]["ratio"]
        a, b = map(sp.Rational, ratio["points"][1]["at"])
        c, d = map(sp.Rational, wedge()["root"])
        self.assertLessEqual(max(a, c), min(b, d))
        self.assertEqual([x["status"] for x in ratio["bands"]], ["excluded", "feasible"])
        self.assertEqual(ratio["points"][1]["status"], "feasible")

    def test_cancelled_poles(self):
        spec = {"fields": 1, "energy": ["(d1^2+b1^2)/2+d1/d1"]}
        with self.assertRaises(ValueError):
            atlas.study(spec | {"points": {"bad": {"state": ["0", "1"]}}})
        path = atlas.study(spec | {"paths": {"p": {"state": ["t", "1"], "interval": ["-1", "1"]}}})
        self.assertEqual(path["paths"]["p"]["points"][1]["status"], "pole")
        with self.assertRaises(ValueError):
            atlas.study(spec | {"tests": {"bad": {"charges": ["0", "1"], "lapse": "1+1/r^2"}}})

    def test_path_hole_at_end(self):
        spec = {
            "fields": 1,
            "energy": ["(d1^2+b1^2)/2"],
            "paths": {"p": {"state": ["t/t", "0"], "interval": ["0", "1"]}},
        }
        data = atlas.study(spec)["paths"]["p"]
        self.assertEqual([s["status"] for s in data["points"]], ["pole", "feasible"])


class Platform(unittest.TestCase):
    def test_resume(self):
        path = ROOT / "examples/workflow/atlas.toml"
        first = workflow.run(path, through="first")
        self.assertEqual(
            workflow.run(path, prior=first),
            json.loads((ROOT / "reports/workflow/atlas.json").read_text()),
        )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = Path(tmp) / "test.json"
            self.assertEqual(
                atlas.main([str(ROOT / "examples/atlas/one.toml"), "--json", str(path)]), 0
            )
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(atlas.main(["--audit", str(path)]), 0)
            self.assertEqual(atlas.main(["--replay", str(path)]), 0)
            data = json.loads(path.read_text())
            data["points"]["regular"]["minimum_squared"]["largest"][0] = "0"
            with self.assertRaises(ValueError):
                atlas.audit(data)

    def test_certificates(self):
        for key in LEAN:
            self.assertEqual(
                atlas_lean.certificate(saved(key)),
                (ROOT / f"examples/atlas/{key}.lean").read_text(),
            )
