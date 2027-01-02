import json
import unittest
from copy import deepcopy

import sympy as sp

from physics_cas import commands, lab, prolong, prolong_lean, workflow
from physics_cas.prolong_model import bounded_expand
from research.prolong_checks import archived, grid, jet_example, simple
from research.prolong_inputs import CASES, EX, FLOW, MAXWELL, OUT, forms, load, recipe


def model(name):
    prev, data, _ = CASES[name]
    return model(prev) | data if prev else data


class Discovery(unittest.TestCase):
    def test_blind(self):
        r = prolong.study(MAXWELL)
        self.assertEqual(simple(r), ["K", "N"])
        self.assertEqual([r["rows"], r["equation_rank"]], [80, 58])
        m = prolong.observe(r, {"order": 2})
        self.assertEqual(simple(m), ["K", "M", "N"])
        self.assertEqual([m["rows"], m["equation_rank"]], [101, 70])
        self.assertEqual(simple(prolong.observe(m, {"order": 3})), simple(m))
        self.assertEqual(jet_example()["at_zero"]["M_uv"], -3)
        self.assertEqual(prolong.study(forms(1, 1, 1))["status"], "unresolved")
        self.assertEqual(prolong.study(MAXWELL | {"guards": []})["laws"], [])

    def test_linear_combinations(self):
        row = prolong.study(model("combine"))
        self.assertEqual(row["tests"], ["1", "A", "B", "C", "D", "E"])
        self.assertEqual(
            [list(map(int, v["weights"])) for v in row["laws"]],
            [[0, -1, 1, 0, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 1]],
        )
        m = prolong.base_model(row["input"])
        for law in row["laws"]:
            self.assertTrue(law["multipliers"])
            prolong.identity(m, law)
            alt = deepcopy(law)
            alt["multipliers"][0][-1] = "0"
            with self.assertRaises(ValueError):
                prolong.identity(m, alt)

    def test_groebner_independently(self):
        for name in ("first", "mixed", "combine", "different", "reverse", "one", "contrast"):
            d = model(name)
            m = prolong.base_model(d)
            gb = sp.groebner([v for _, _, v in m.zero], *m.variables, order="grevlex", domain=sp.QQ)
            cols = [
                sp.Poly(gb.reduce(sp.expand(m.product * x))[1], *m.variables).as_dict()
                for x in m.tests
            ]
            row = prolong.study(d)
            if not cols[0]:
                self.assertEqual(row["status"], "inconsistent")
                continue
            mat = sp.Matrix([[c.get(t, 0) for c in cols] for t in set().union(*cols)])
            self.assertEqual(len(row["laws"]), len(cols) - mat.rank())
            for law in row["laws"]:
                self.assertTrue(
                    (mat * sp.Matrix(list(map(sp.Rational, law["weights"])))).is_zero_matrix
                )

    def test_stronger_power_avoids_vacuous_inference(self):
        d = model("cubic")
        r = prolong.study(d)
        self.assertEqual(r["power"], 5)
        self.assertEqual(r["status"], "inconsistent")
        self.assertEqual(simple(r), ["1"])
        m = prolong.base_model(d)
        gb = sp.groebner([v for _, _, v in m.zero], *m.variables, order="grevlex", domain=sp.QQ)
        for k in range(1, 6):
            self.assertEqual(gb.reduce(m.product**k)[1] == 0, k == 5)
            self.assertEqual(r["history"][k - 1]["status"], "inconsistent" if k == 5 else "found")
        self.assertIn("guardPower", prolong_lean.certificate(r))

    def test_commutation_and_constants(self):
        data = {
            "axes": ["t", "u", "v"],
            "fields": {"x": ["t", "u", "v"], "y": []},
            "outputs": {"F": "x*y", "G": "x"},
            "depends": {"F": [], "G": ["t", "u", "v"]},
            "guards": ["G_v_u_t"],
            "order": 3,
        }
        row = prolong.study(data)
        self.assertEqual(simple(row), ["F"])
        self.assertIn("c2_1", prolong_lean.certificate(row))
        r = prolong.study(data | {"guards": [], "tests": {"A": "2*G", "B": "G"}})
        self.assertEqual(r["laws"][0]["multipliers"], [])
        self.assertEqual(r["laws"][0]["weights"], ["0", "-1/2", "1"])
        self.assertTrue(prolong_lean.certificate(r))
        no = prolong.study(data | {"guards": []})
        self.assertFalse(no["laws"])
        with self.assertRaises(ValueError):
            prolong_lean.certificate(no)

    def test_invalid(self):
        for extra in (
            {"axes": ["u", "u"]},
            {"axes": ["v", "u", "v_x"]},
            {"order": False},
            {"guards": ["P_t"]},
            {"guards": ["R_v_v"]},
            {"guards": ["M_v"]},
            {"max_power": 0},
            {"max_power": True},
            {"degree": 5},
            {"guards": 0},
            {"outputs": {}},
            {"depends": {}},
            {"tests": {"A": "P/R"}},
            {"tests": {"A": "M**(-3)"}},
            {"tests": {"A": "sqrt(R)"}},
            {"tests": {"A": "N*u"}},
            {"tests": {"A": "__import__('os')"}},
            {"tests": {"A": 1}},
            {"fields": {"u": ["v"]}},
            {"typo": "1"},
        ):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                prolong.study(MAXWELL | extra)
        with self.assertRaises(ValueError):
            bounded_expand(sum(sp.symbols("x:12")) ** 11)
        with self.assertRaises(ValueError):
            prolong.observe(prolong.study(MAXWELL), {"axes": ["x"]})

    def test_forgery(self):
        r = prolong.study(model("cubic"))
        for k, v in (
            ("power", 1),
            ("input", {}),
            ("tests", []),
            ("laws", []),
            ("history", []),
            ("guard", "1"),
            ("status", "found"),
            ("equation_rank", 0),
            ("extra", 0),
        ):
            with self.subTest(k=k), self.assertRaises(ValueError):
                prolong.audit(r | {k: v})
        r["laws"][0]["weights"][0] = "0"
        with self.assertRaises(ValueError):
            prolong.audit(r)


class Archive(unittest.TestCase):
    def test_registry(self):
        self.assertEqual(commands.engine("prolong"), prolong)
        self.assertEqual(commands.FORMATS[prolong.FORMAT], "prolong")
        self.assertEqual(FLOW.read_text(), recipe())
        self.assertEqual(workflow.replay(OUT.parent / "workflow/prolong.json"), workflow.run(FLOW))

    def test_examples(self):
        for name, (_, data, status) in CASES.items():
            self.assertEqual(data, load(name))
            row = prolong.study(model(name))
            self.assertEqual(row["status"], status)
            path = OUT / f"{name}.json"
            self.assertEqual(path.read_text(), lab.encode(row))
            self.assertEqual(prolong.replay(path), row)
            self.assertEqual((EX / f"{name}.lean").read_text(), prolong_lean.certificate(row))

    def test_grid(self):
        stored = json.loads((OUT / "grid.json").read_text())
        self.assertEqual(len(stored["records"]), 49)
        small = grid(3)
        self.assertEqual(
            [r for r in stored["records"] if max(r["r"], r["s"]) <= 3], small["records"]
        )
        self.assertEqual(stored["point_counterexample"], small["point_counterexample"])
        self.assertEqual(
            sum(r["second"]["status"] == "inconsistent" for r in stored["records"]), 42
        )

    def test_kernel(self):
        for key in ("spin", "point"):
            r = json.loads((OUT / f"{key}.json").read_text())
            archived(r, key)
            with self.assertRaises(ValueError):
                archived(r | {"sources": {}}, key)
