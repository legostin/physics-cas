"""Noisy constitutive inversion, ambiguity, exact products and law search."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import commands, field, lab, optics, products, workflow
from physics_cas.constitutive import diagonal
from physics_cas.contrast import dot
from physics_cas.optics_discover import directions
from physics_cas.optics_lean import certificate
from physics_cas.optics_models import TENSOR, model, readings, root_bounds
from physics_cas.products import Band, Log, fit, project
from research.optics_checks import compare_ratios, independent, vacuum
from research.optics_inputs import GAUGE, ROOT, SHORT, blind, cases, menu, split


def small(*values):
    return {
        "states": ["s"],
        "data": {f"r{i}": ["band", tag, value] for i, (tag, value) in enumerate(values)},
    }


class PositiveTests(unittest.TestCase):
    def test_roots(self):
        self.assertEqual(Log(8, 6).show(), ["2", 2])
        self.assertEqual(Log(2, 3) * 3, Log(2))
        self.assertEqual(Log(25, 2) - Log(5), 0)
        self.assertEqual((Log(2, 2) + Log(3, 3)).show(), ["72", 6])
        self.assertEqual(Log(1, 300), 0)
        with self.assertRaises(ValueError):
            Log(0)

    def test_filter(self):
        for a in (Q(1), Q(1, 10**38), Q(9, 7), Q(2**101 - 1, 2**29), Q(10000001, 10000000)):
            lo, hi = products.log_bounds(a)
            value = sp.log(sp.Rational(a)).evalf(80) * 10**11
            self.assertTrue(lo <= value <= hi)
            self.assertEqual(Log(a) * 120 > 0, a > 1)
        self.assertEqual(Log(9, 337), Log(3, 337) * 2)
        self.assertGreater(Log(Q(10**33 + 1, 10**33), 67), 0)

    def test_irrational_projection(self):
        rows = [Band("a", (1, 1), 2, 4), Band("b", (1, -1), 3, 5)]
        self.assertEqual(project(rows, (1, 0))["range"], [["6", 2], ["20", 2]])
        self.assertEqual(project(rows, (0, 0))["range"], [["1", 1], ["1", 1]])
        for goal in ((1, 0), (1, -2), (3, 2)):
            result = project(rows, goal)
            for j, k in enumerate(("lower", "upper")):
                point = list(map(Log.parse, result[k]["point"]))
                self.assertEqual(dot(goal, point), Log.parse(result["range"][j]))

    def test_invisible(self):
        rows = [Band("x", (1, 1), 1, 1)]
        r = project(rows, (1, 0))
        self.assertIsNone(r["range"])
        self.assertEqual(r["ray"], ["1", "-1"])

    def test_joint_infeasible(self):
        rows = [Band("a", (1,), 1, 5), Band("b", (1,), 1, 2), Band("c", (1,), 3, 4)]
        # Every relation in this basis separately admits 1.
        self.assertEqual(products.relations(rows), [{"a": -1, "b": 1}, {"a": -1, "c": 1}])
        item = fit(rows)
        self.assertLess(Log.parse(item["product"]), 0)
        self.assertEqual(set(item["conflict"]), {"b", "c"})

    def test_endpoint(self):
        self.assertIn("point", fit([Band("x", (1,), 1, 2), Band("y", (1,), 2, 5)]))
        with self.assertRaises(ValueError):
            Band("z", (1,), 0, 1)

    def test_order_above_precision(self):
        q = Q(1, 10**60)
        self.assertIn("conflict", fit([Band("a", (0,), 1 + q, 1 + q)]))
        self.assertIn("point", fit([Band("a", (0,), 1 - q, 1 + q)]))


class OpticsTests(unittest.TestCase):
    def test_coefficients(self):
        p = optics.read(menu())
        for i, j, k in ("xyz", "yzx", "zxy"):
            m = p.models["common"]
            point = list(map(Log, (1, 2, 3, 4, 5)))
            n = dict(zip("xyz", (Q(2), Q(3), Q(4)), strict=True))
            self.assertEqual(dot(m.vector("cell.N" + i + j), point), Log(n[i]))
            self.assertEqual(dot(m.vector("cell.Y" + i + j), point), Log(5 * n[k] / n[j]))
            self.assertEqual(dot(m.vector("cell.Y" + i + "s"), point), Log(n[k] * n[j]))

    def test_power(self):
        v = readings("echo", ["power", "s.Yxy", "4", "1/9", "1/2"])
        self.assertEqual([r.outer[0] for r in v], [Q(1, 2), 2])
        self.assertEqual(readings("echo", ["power-", "s.Yxy", "4", "1/9", "1/2"]), v[1:])
        self.assertEqual(readings("echo", ["power+", "s.Yxy", "4", "1/9", "1/2"]), v[:1])
        zero = readings("echo", ["power", "s.Yxy", "4", ["0", "1/9"], "1/2"])
        self.assertEqual(len(zero), 1)
        self.assertEqual(zero[0].inner, (Q(1, 2), Q(2)))

    def test_irrational_power_is_conservative(self):
        low, high = root_bounds(Q(3, 11))
        self.assertTrue(low**2 < Q(3, 11) < high**2)
        spec = {"states": ["s"], "data": {"p": ["power", "s.Yxy", "11", "3", "1"]}}
        results = optics.study(spec)["training"]["models"]
        self.assertEqual(results["metric"]["status"], "unresolved")
        self.assertEqual(results["diagonal"]["status"], "unresolved")

    def test_difference(self):
        spec = {
            "states": ["s"],
            "data": {"a": ["difference", "s.Nxy/s.Nxz", ["1", "1"], ["1", "2"]]},
        }
        r = optics.study(spec)
        self.assertIsNone(r["observations"][0][0][3])
        self.assertEqual(r["training"]["models"]["metric"]["status"], "excluded")
        self.assertEqual(r["training"]["models"]["diagonal"]["status"], "unresolved")

    def test_pvlas(self):
        r = optics.study(split(12, 17))
        self.assertEqual(r["training"]["models"]["metric"]["status"], "compatible")
        r = optics.study(split(Q(5, 2), 1))
        self.assertEqual(r["training"]["minimal"], ["electric"])
        self.assertEqual(vacuum()["difference"], "-4*c1 + c2")

    def test_invalid_inputs(self):
        base = small(("s.Nxs", "1"))
        for invalid in (
            {"states": []},
            {"data": {}},
            {"unknown": True},
            {"opened": {}},
            {"queries": {"x": "s.Nxx"}},
            {"drivers": {"metric": {"ey": 1}}},
            {"drivers": {"a": {"ey": True}}},
            {"terms": 1},
            {"discover": 1, "shared": []},
            {"points": {"v": ["s.Nxs", "0.9", 1]}},
            {"data": {"x": ["power", "s.Yxy", "1", "1", "1"]}},
            {"data": {"x": ["power", "s.Nxy", "1", "0", "1"]}},
            {"data": {"x": ["power", "s.Yxy/s.Yxs", "1", "0", "1"]}},
            {"data": {"x": ["difference", "s.Nxs/s.Nxy", ["-2", "-1"], "1"]}},
            {"data": {"x": ["band", "s.Nxs", "0"]}},
        ):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                optics.read(base | invalid)

    def test_cross_state(self):
        spec = {
            "states": ["a", "b"],
            "drivers": {"coupling": GAUGE},
            "data": {
                "one": ["band", "a.Fey", "2"],
                "two": ["band", "b.Fey", "3"],
                "joint": ["power-", "b.Yxy/a.Yxy", "1", "1/25", "1"],
            },
        }
        self.assertEqual(optics.study(spec)["training"]["remaining"], ["coupling"])
        s = optics.study(spec | {"shared": ["coupling"]})["training"]
        self.assertEqual(s["remaining"], [])
        self.assertEqual(s["models"]["diagonal"]["status"], "compatible")

    def test_support(self):
        spec = small(("s.Fex", "2"), ("s.Fey", "3")) | {
            "terms": 2,
            "drivers": {"x": {"ex": 1}, "y": {"ey": 1}},
        }
        r = optics.study(spec)
        self.assertEqual(r["training"]["minimal"], ["x+y"])

    def test_normalization(self):
        s = small(("s.Nxs", "3"), ("s.Yxs", "2")) | {"queries": {"scale": "s.a", "speed": "s.Nxy"}}
        queries = optics.study(s)["training"]["models"]["metric"]["branches"][0]["queries"]
        self.assertIsNone(queries["scale"]["range"])
        self.assertEqual(queries["speed"]["range"], [["3", 1], ["3", 1]])

    def test_mixed_hessian(self):
        e, b = sp.symbols("a b c"), sp.symbols("d e f")
        with self.assertRaisesRegex(ValueError, "диагональная"):
            diagonal(e[0] * b[0], e, b, dict.fromkeys(e + b, 0))

    def test_limits(self):
        s = small(("s.Nxs", "1"))
        with self.assertRaisesRegex(ValueError, "32"):
            optics.read(s | {"discover": 1})
        rows = {f"p{i}": ["power", "s.Yxy", "1", "1/9", "1"] for i in range(8)}
        with self.assertRaisesRegex(ValueError, "семи"):
            optics.read(s | {"data": rows})


class DiscoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = optics.study(menu())
        cls.blind = optics.study(blind())

    def test_mechanisms(self):
        t = self.plan["training"]
        self.assertEqual(t["minimal"], ["common", "electric", "magnetic"])
        self.assertEqual(t["models"]["metric"]["identities"], [{"xy": 1, "yz": 1, "zx": 1}])
        self.assertEqual([b["status"] for b in t["models"]["metric"]["branches"]], ["excluded"] * 8)
        self.assertEqual(self.plan["plan"]["selected"], ["nxs", "nzy"])
        self.assertEqual(
            [len(p["branches"]) for p in self.plan["plan"]["pairs"].values()], [64] * 3
        )
        r = compare_ratios(optics.read(menu()))
        self.assertGreater(Log.parse(r["threshold"]), Log(Q(101, 100)))
        self.assertLess(Log.parse(r["threshold"]), Log(Q(102, 100)))

    def test_no_single_separates(self):
        for trial in self.plan["plan"]["trials"]:
            if len(trial["points"]) < 2:
                self.assertEqual(trial["overlap"], 3)
        self.assertFalse(optics.study(menu("21/20"))["plan"]["selected"])

    def test_overlap(self):
        p = optics.read(menu())
        result = optics.compare(p, self.plan["training"], "electric", "magnetic", ("nxs", "nxy"))
        self.assertEqual(result["status"], "overlap")
        self.assertEqual(set(result["readings"]), {"nxs", "nxy"})

    def test_holdout(self):
        _, reader = cases()
        for name in ("common", "electric", "magnetic"):
            row = optics.observe(self.plan, reader["read_" + name])
            self.assertEqual(row["plan"], self.plan["plan"])
            self.assertEqual(row["validation"]["remaining"], [name])
            with self.assertRaises(ValueError):
                optics.observe(row, reader["read_" + name])
        with self.assertRaises(ValueError):
            optics.observe(self.plan, {"opened": {"nxs": "1"}})
        self.assertNotIn("opened", self.plan["input"])

    def test_sharp_integer_bound(self):
        d = self.blind["discovery"]
        self.assertEqual(d["directions"], 7448)
        self.assertEqual(d["candidates"], {"law0": GAUGE})
        self.assertEqual(d["viable"], [3])
        ext = d["rigidity"]
        self.assertEqual(ext["through"], 90)
        self.assertEqual(len(ext["forced"]), 6)
        for i, j, n in ext["forced"]:
            self.assertLess(Q(d["rules"][i]["upper"]) ** n, Q(d["rules"][j]["lower"]))
        rhs = Q(d["rules"][6]["lower"])
        self.assertGreater(Q(d["rules"][0]["upper"]) ** (6 * 91), rhs)
        self.assertEqual(len(list(directions(6, 1))), 364)

    def test_rival(self):
        r = self.blind["discovery"]["rigidity"]["rival"]
        m = model(["cell"], ("rival",), {"rival": r["exponents"]}, [])
        point = list(map(Log.parse, r["point"]))
        case = optics.read(blind()).cases[r["branch"]]
        for row in m.rows(case, True):
            self.assertTrue(Log(row.lo) <= dot(row.row, point) <= Log(row.hi))
        independent(case, SHORT, [r["exponents"][k] for k in TENSOR])

    def test_independent_sign_flip(self):
        s = blind()
        for tag in ("zzfirst", "zzsecond"):
            del s["data"][tag]
        s.pop("queries")
        r = optics.study(s)
        self.assertEqual(len(r["discovery"]["viable"]), 8)
        self.assertLess(r["discovery"]["rigidity"]["through"], 90)
        self.assertEqual(r["discovery"]["candidates"], {"law0": GAUGE})

    def test_different_direction(self):
        data = {t: ["band", "s.F" + t, "2" if i == 3 else "1"] for i, t in enumerate(TENSOR)}
        r = optics.study({"states": ["s"], "data": data, "discover": 1})
        self.assertEqual(r["discovery"]["candidates"], {"law0": {"mx": 1}})
        self.assertEqual(r["training"]["remaining"], ["law0"])

    def test_free_contradiction(self):
        s = small(("s.Nxs", "1"), ("s.Nxs", "2")) | {"discover": 1}
        r = optics.study(s)
        self.assertEqual(r["discovery"]["viable"], [])
        self.assertEqual(r["training"]["remaining"], [])

    def test_export(self):
        settings = cases()[1]["fields"]
        spec = optics.export(self.blind, settings)
        f = field.experiment(spec)
        self.assertEqual(f.report["equations"]["A"], "-A_t_t + 16*A_x_x/25")
        self.assertEqual(len(f.report["search"]["basis"]), 18)
        with self.assertRaises(ValueError):
            optics.export(self.blind, settings | {"branch": 0})

    def test_replay(self):
        obj = deepcopy(self.blind)
        obj["discovery"]["rigidity"]["through"] = 91
        with self.assertRaises(ValueError):
            optics.audit(obj)
        self.assertIn("Optics.gap", certificate(self.blind))
        with self.assertRaises(ValueError):
            certificate(optics.study(small(("s.a", "1"))))

    def test_commands(self):
        with (
            tempfile.TemporaryDirectory() as td,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            path = Path(td) / "plan.json"
            opened = path.with_name("out.json")
            root = ROOT / "optics"
            self.assertEqual(optics.main([str(root / "plan.toml"), "--json", str(path)]), 0)
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(
                optics.main(
                    [
                        "--resume",
                        str(path),
                        "--read",
                        str(root / "read_common.toml"),
                        "--json",
                        str(opened),
                    ]
                ),
                0,
            )
            self.assertEqual(json.loads(opened.read_text())["validation"]["remaining"], ["common"])
            path.write_text(lab.encode(self.blind | {"observations": []}))
            self.assertEqual(optics.main(["--audit", str(path)]), 1)

    def test_workflow(self):
        src = ROOT / "workflow" / "optics.toml"
        with patch.object(Path, "read_text", autospec=True, side_effect=Path.read_text) as mock:
            plan = workflow.run(src, through="plan")
            self.assertEqual(len(mock.call_args_list), 2)
        final = workflow.run(src, prior=plan)
        self.assertEqual(final["results"]["blind"], self.blind)
        self.assertEqual(final["results"]["opened"]["validation"]["remaining"], ["common"])
