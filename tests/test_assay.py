import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random

from physics_cas import assay, assay_lean, commands, lab, workflow
from physics_cas.assay_data import SIDES, compile_model, component, distance
from physics_cas.assay_design import neighbors
from physics_cas.contrast import dot
from research.assay_audit import audit, hull, strict
from research.assay_checks import PROOFS, validate
from research.assay_figure import figure
from research.assay_inputs import EX, FLOW, OUT, ROOT, demo, load


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class SharpBounds(unittest.TestCase):
    def test_rays_with_opposite_signs_or_touch(self):
        for x, y, e in (
            ([-4, -1], [1, 4], 2),
            ([1, 4], [4, 6], 0),
            ([1, 2], [5, 7], 1),
            ([-7, -5], [-2, -1], 1),
            ([1, 4], [2, 3], 0),
            ([-1, 0], [4, 6], 4),
        ):
            for a, b in ((x, y), (y, x)):
                d, z = distance(list(map(Q, a)), list(map(Q, b)))
                self.assertEqual(d, e)
                for (r, s), interval in zip(z, (a, b), strict=True):
                    self.assertGreaterEqual(r, 1)
                    self.assertLessEqual(interval[0], s / r)
                    self.assertLessEqual(s / r, interval[1])
                self.assertEqual(max(abs(i - j) for i, j in zip(*z, strict=True)), d)

    def test_toy_mixture(self):
        z = assay.study(demo())
        self.assertEqual(z["designs"]["sign"]["value"], "1")
        self.assertEqual(
            z["designs"]["sign"]["pair"], {"A": {"M": "1"}, "B": {"O": "1/2", "P": "1/2"}}
        )
        self.assertEqual(z["rounded"][1]["margin"], "9/10")
        self.assertFalse(z["designs"]["raw"]["bias"]["stable"])

    def test_grid_neighbors(self):
        v = [Q(1, 6), Q(1, 3), Q(1, 2)]
        rows = list(neighbors(v, 5))
        self.assertEqual(len(rows), 3)
        for row in rows:
            self.assertEqual(sum(row), 1)
            self.assertTrue(all((5 * t).denominator == 1 for t in row))
        self.assertEqual(list(neighbors(v, 6)), [tuple(v)])

    def test_program_order(self):
        g = Random(993)
        for n in range(24):
            d = demo()
            for k in ("M", "X"):
                d["basis"][k] = [g.randrange(-6, 7), g.randrange(-4, 5)]
            for k in SIDES:
                d[k] = [sorted(g.choices(range(-5, 5), k=2))]
            d["triples"] = True
            r = assay.study(d)
            f = r["designs"]
            self.assertLessEqual(Q(f["sign"]["value"]), Q(f["gap"]["value"]) / 2)
            self.assertLessEqual(Q(r["pairs"][0]["noise"]), Q(r["triples"]["noise"]))
            self.assertLessEqual(Q(r["triples"]["noise"]), Q(f["gap"]["noise"]))
            for row in r["rounded"]:
                self.assertLessEqual(Q(row["margin"]), Q(f["sign"]["value"]))

    def test_flat_and_empty_axes(self):
        z = assay.study(
            demo() | {"basis": {"P": [1], "O": [0]}, "left": [], "right": [], "parameters": []}
        )
        self.assertEqual(z["corners"], 2)
        self.assertEqual(z["status"], "overlap")
        self.assertEqual(z["rounded"], [])
        self.assertTrue(z["designs"]["raw"]["bias"]["stable"])

    def test_unknown_additive_part(self):
        base = demo()
        shifted = demo()
        shifted["basis"] = {
            k: [v[0] + 3 if type(v[0]) is int else "7/2", v[1] - 4]
            for k, v in base["basis"].items()
        }
        for f in (base, shifted):
            f["alloys"] = {"third": {"P": "1/3", "O": "2/3"}}
        a, b = map(assay.study, (base, shifted))
        self.assertEqual(a["pairs"], b["pairs"])
        for k, v in a["designs"].items():
            self.assertEqual(v["value"], b["designs"][k]["value"])

    def test_boundary_of_classifier(self):
        z = assay.study(demo() | {"left": [[-2, 0]], "right": [[0, 1]]})
        self.assertEqual(z["status"], "overlap")
        self.assertEqual(z["designs"]["raw"]["bias"]["radius"], "0")

    def test_approach_zero_reference(self):
        for w in ([0, 0], [1, 1], [-1, 0]):
            d = demo()
            d["basis"]["P"] = w
            with self.assertRaises(ValueError):
                assay.study(d)

    def test_alias_and_data_errors(self):
        for extra in [
            {"unexpected": 1},
            {"parameters": ["x", "x"]},
            {"reference": ["O", "O"]},
            {"left": [[0, -1]]},
            {"left": [[False, 1]]},
            {"basis": {"M": [1, 2]}},
            {"alloys": {"P": {"M": 1}}},
            {"alloys": {"N": {"N": 1}}},
            {"alloys": {"A": {"M": 2, "O": -1}}},
            {"alloys": {"A": {"P": "1/2"}}},
            {"triples": "True"},
            {"rounding": [1, 1]},
            {"rounding": [False]},
            {"readings": []},
            {"readings": [["d4", 0, 0]]},
            {"readings": [["ref", 1, -1]]},
        ]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                assay.study(demo() | extra)


class Opening(unittest.TestCase):
    def test_silent_vs_no_information(self):
        r = assay.study(demo())
        self.assertEqual(assay.observe(r, {"readings": [["sign", 0, 0]]})["status"], "silent")
        self.assertEqual(assay.observe(r, {"readings": [["ref", 1, 1]]})["status"], "both")
        self.assertEqual(
            assay.observe(r, {"readings": [["ref", 0, 0], ["sign", 1, 1]]})["status"], "excluded"
        )

    def test_bands_internal_vertex(self):
        d = demo() | {"readings": [["ref", 2, 2], ["sign", 3, 3]]}
        z = assay.study(d)
        self.assertEqual(z["status"], "right")
        hit = [f for f in z["fits"] if f["extra"] == "0"]
        self.assertEqual(len(hit), 1)
        self.assertEqual(hit[0]["point"], ["3/2"])
        self.assertEqual(hit[0]["amplitude"], "2")
        self.assertEqual(len(hit[0]["weights"]), 2)

    def test_conflicting_duplicate(self):
        r = assay.study(demo() | {"readings": [["ref", 1, 1], ["ref", 2, 2]]})
        self.assertEqual(r["status"], "excluded")
        self.assertEqual(min(Q(z["extra"]) for z in r["fits"]), Q(1, 2))
        with self.assertRaises(ValueError):
            assay.observe(r, {"readings": [["ref", 1, 2]]})

    def test_signed_and_alias(self):
        for s in (-1, 1):
            d = demo() | {"readings": [["ref", s, s], ["O", "M", s, s]]}
            r = assay.study(d)
            self.assertEqual(r["status"], "left")
            self.assertEqual([v["amplitude"] for v in r["fits"] if v["extra"] == "0"], [str(s)])

    def test_sign_only_with_nonzero_reference(self):
        for t, status in ((-1, "left"), (1, "right"), (0, "excluded")):
            r = assay.study(demo() | {"readings": [["ref", 1, 1], ["d2", t, t]]})
            self.assertEqual(r["status"], status)

    def test_tampering(self):
        for field in ("weights", "spread", "margins", "prices"):
            r = assay.study(demo())
            r["designs"]["sign"][field] = {}
            with self.assertRaises(ValueError):
                assay_lean.certificate(r)

    def test_two_probes(self):
        self.assertEqual(saved("one")["status"], "both")
        self.assertEqual(saved("second")["status"], "both")
        z = saved("joint")
        self.assertEqual(z["status"], "left")
        self.assertEqual(saved("flip")["status"], "left")
        for f in z["fits"]:
            other = next(
                r
                for r in saved("flip")["fits"]
                if r["side"] == f["side"] and r["sign"] == -f["sign"]
            )
            self.assertEqual(other["extra"], f["extra"])
        self.assertEqual(saved("null")["status"], "excluded")
        self.assertEqual(saved("loose")["status"], "both")


class Composition(unittest.TestCase):
    def test_universal_blind_spot(self):
        r = saved("wide")
        m = compile_model(r["input"])
        b = r["designs"]["raw"]["bias"]
        values = []
        for k in SIDES:
            f = b[k]
            v = m.evaluate(tuple(map(Q, f["point"])))
            vals = [Q(f["amplitude"]) * (x + Q(t)) for x, t in zip(v, f["offsets"], strict=True)]
            values.append(vals)
        for x, y in combinations(m.catalog, 2):
            w = [a - c for a, c in zip(m.catalog[x], m.catalog[y], strict=True)]
            self.assertEqual(dot(w, values[0]), dot(w, values[1]))
        self.assertGreater(dot(m.ref, values[0]), 0)

    def test_order_and_cost_of_beryllium(self):
        a = Q(saved("wide")["designs"]["sign"]["value"])
        b = Q(saved("noBe")["designs"]["sign"]["value"])
        self.assertTrue(9 < a / b < 10)
        self.assertEqual(saved("noBe")["separated"], 0)

    def test_alternative_widths(self):
        self.assertEqual(saved("area")["pairs"][0]["pair"], ["Ti", "V"])
        self.assertEqual(saved("coulomb")["separated"], 27)
        self.assertEqual(saved("ten")["separated"], 16)
        self.assertEqual(saved("wide")["separated"], 0)
        self.assertEqual(saved("fixedWide")["separated"], 3)

    def test_nominal_recipe_and_mass_error(self):
        m = compile_model(load("wide"))
        p = saved("wide")["rounded"][2]
        tau = Q(p["mass_tolerance"])
        for c in m.corners:
            a, b = [component(m.names, p["pair"][i]) for i in ("A", "B")]
            d = c.direction * (dot(a, c.values) - dot(b, c.values))
            self.assertGreaterEqual(d, 2 * tau * (max(c.values) - min(c.values)))

    def test_hull_edge_touch(self):
        x = hull([(0, 0, 1), (2, 0, 1), (1, 1, 1), (0, 0, 1)])
        y = hull([(1, 0, 1), (1, -1, 1), (1, -2, 1)])
        self.assertFalse(strict(x, y) or strict(y, x))
        self.assertEqual(len(y), 2)
        y = [(1, -1, 1)]
        self.assertTrue(strict(x, y) or strict(y, x))

    def test_independent_enumeration(self):
        z = json.loads((ROOT / "reports/workflow/assay.json").read_text())["results"]
        meta = audit(z)
        self.assertEqual(len(meta["separated"]), 71)
        self.assertEqual(meta["parameter_points"], 324)
        self.assertEqual(z["three"]["triples"]["count"], 351)

    def test_physical_transfer(self):
        out = saved("controls")["transfer"]
        for z in out.values():
            t = z["fixedWide"]
            self.assertGreater(Q(t["minimum"]["d1000"]), Q("0.0000917"))
            self.assertLess(Q(t["filter"]), 5906)
            self.assertEqual(t["mixture_signs"], [1, -1])

    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/assay.json").read_text())
        z = validate(flow["results"])
        self.assertEqual(saved("controls"), z)
        self.assertEqual(figure(flow["results"], z), (OUT / "materials.svg").read_text())
        for k, r in flow["results"].items():
            self.assertEqual(r, saved(k))

    def test_proofs(self):
        for k in PROOFS:
            p = assay_lean.certificate(saved(k))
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
                assay.main([str(EX / "demo.toml"), "--json", str(p), "--emit", str(e)]), 0
            )
            self.assertIn("Гарантированный", stream.getvalue())
            self.assertEqual(e.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(assay.main(["--audit", str(p)]), 0)
            self.assertEqual(
                assay.main(["--resume", str(OUT / "wide.json"), "--read", str(EX / "direct.toml")]),
                0,
            )
