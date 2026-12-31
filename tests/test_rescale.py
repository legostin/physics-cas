import contextlib
import io
import json
import unittest
from fractions import Fraction as Q
from unittest.mock import patch
from xml.etree import ElementTree

from physics_cas import (
    dilation,
    flux,
    lab,
    rescale,
    rescale_fit,
    rescale_lean,
    workflow,
)
from research.rescale_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(key):
    return json.loads((OUT / (key + ".json")).read_text())


def solve(rows, names=None, readings=None):
    return rescale.study(
        {"mode": "fit", "axes": names or ["x"], "equations": rows, "readings": readings or []}
    )


class Fits(unittest.TestCase):
    def test_no_cutoff(self):
        huge = 10**32
        r = solve([["a", 3, huge, "1/7"], ["b", 1, 0, 1]])
        self.assertEqual(r["result"]["families"][0]["point"], [str(7 * huge)])
        self.assertEqual(r["result"]["cost"], 1)
        self.assertEqual(r["stability"]["radius"], "1/2")
        self.assertEqual(rescale.audit(r), r)

    def test_all_solutions(self):
        r = solve([["a", 0, 7, 1, 2, 3]], ["a", "b", "c"], [["known", 2, 4, 6], ["free", 0, 0, 1]])
        (f,) = r["result"]["families"]
        self.assertEqual(f["point"], ["7", "0", "0"])
        self.assertEqual(f["free"], ["b", "c"])
        self.assertEqual(f["basis"], [["-2", "1", "0"], ["-3", "0", "1"]])
        self.assertEqual(f["readings"]["known"], {"at": "14", "slopes": ["0", "0"]})
        self.assertEqual(f["readings"]["free"]["slopes"], ["0", "1"])
        self.assertEqual(rescale.audit(r), r)

    def test_single_equation(self):
        for price, right, tag in (
            (1, 1, "broken"),
            (0, 1, "impossible"),
            (2, 0, "exact"),
            (0, 0, "exact"),
        ):
            r = solve([["x", price, right, 0]])
            self.assertEqual(r["status"], tag)
            src = rescale_lean.certificate(r)
            self.assertIn("intro z0" + (" b0" if price else "") + " h0", src)
            self.assertNotIn("rename h", src)

    def test_shared_cost(self):
        r = solve([["a", 3, 0, 1], ["b", 4, 1, 1], ["c", 10**20, 5, 0]])
        self.assertEqual(r["result"]["families"][0]["omitted"], [0, 2])
        self.assertEqual(r["stability"]["radius"], "1/7")
        self.assertEqual(len(r["stability"]["check"]["families"]), 2)

    def test_forced(self):
        r = solve([["a", 0, 0, 1], ["b", 6, 4, 1]])
        self.assertEqual(r["stability"]["status"], "forced")
        self.assertEqual(rescale.audit(r), r)

    def test_redundancy(self):
        r = solve([["a", 2, 3, "1/2"], ["b", 2, 6, 1], ["c", 4, 2, 1]])
        self.assertEqual(r["result"]["cost"], 4)
        self.assertEqual(len(r["result"]["families"]), 2)
        self.assertEqual(r["stability"], {"status": "tie", "radius": "0"})

    def test_hard_conflict(self):
        r = solve([["a", 2, 1, 2], ["b", 0, 0, 1], ["c", 0, 1, 1]])
        self.assertEqual(r["status"], "impossible")
        self.assertEqual(set(r["result"]["conflicts"][0]), {"1", "2"})
        self.assertIsNone(r["result"]["cost"])

    def test_input(self):
        for bad in (
            [],
            [["a", 1, 1]],
            [[5, 1, 1, 1]],
            [["x", True, 1, 0]],
            [["x", 1.5, 0, 0]],
            [["x", 1, "2/0", 1]],
            [["a", 0, 1, 1], ["a", 0, 2, 1]],
            [[f"x{i}", 1, 0, 1] for i in range(17)],
            [["x", 1, 1, "1) := by sorry"]],
            [["x", -3, 0, 1]],
        ):
            with self.assertRaises(ValueError):
                solve(bad)
        with self.assertRaises(ValueError):
            solve([["x", 1, 1, 2]], readings=[["f", 1, 2]])
        with self.assertRaises(ValueError):
            rescale.study(load("demo") | {"anchor": "l"})
        with self.assertRaises(ValueError):
            rescale.observe(saved("demo"), {"mode": "fit"})


class Model(unittest.TestCase):
    def test_change_of_prices(self):
        r = saved("demo")
        self.assertEqual(
            r["result"]["families"][0]["point"], list(map(str, [-8, -2, -2, 0, 3, -3, 3, -3]))
        )
        self.assertEqual(r["result"]["families"][0]["readings"]["potential"]["at"], "42")
        self.assertEqual(r["stability"]["radius"], "1437683238/9129786775")
        self.assertEqual(saved("strict")["status"], "impossible")
        self.assertEqual(saved("flat")["result"]["families"][0]["offsets"], {"H": "6"})
        self.assertEqual(saved("leading")["result"]["families"][0]["free"], ["dx", "dy"])
        self.assertEqual(rescale.study(r["program"])["result"], r["result"])

    def test_trial(self):
        for key in ("jump", "control"):
            t = saved(key)
            a, b = t["row"], t["destination"]
            x, y, g = flux.project(a["raw"])
            self.assertEqual(flux.project(b["raw"]), (x // 5, y * 5, g // 5))
            self.assertGreater(Q(a["energy"][0]), 0)
            self.assertGreater(Q(t["defect"][0]), 0)
            self.assertEqual(Q(t["energy"][0]), 5**14 * Q(t["normalized"][0]))
            self.assertGreater(Q(t["drop"][0]), 54)
            self.assertEqual(t["gauge_squared_factor"], 125**2)
        self.assertLess(Q(saved("jump")["energy"][1]), 0)
        self.assertGreater(Q(saved("control")["energy"][0]), 0)

    def test_unavailable(self):
        s = load("jump")
        for v in (
            {"start": [1, 1, 79966]},
            {"start": [5, 1, 79834]},
            {"factor": True},
            {"factor": 1},
            {"factor": 3, "start": [3, 1, 79866]},
            {"start": [5, -1, 79830]},
        ):
            with self.assertRaises(ValueError):
                rescale.study(s | v)

    def test_independent_check(self):
        with (
            patch.object(rescale_fit, "search", side_effect=AssertionError),
            patch.object(dilation, "locate", side_effect=AssertionError),
        ):
            for key in inputs():
                t = saved(key)
                self.assertEqual(rescale.audit(t), t)

    def test_wrong_boundary(self):
        for radius in ("0", "3/2", "1/7", "12/30"):
            z = saved("demo")
            z["stability"]["radius"] = radius
            with self.assertRaises(ValueError):
                rescale.audit(z)

    def test_incomplete(self):
        for key in ("tie", "demo"):
            r = saved(key)
            r["result"]["families"].pop()
            with self.assertRaises(ValueError):
                rescale.audit(r)
        r = saved("demo")
        r["result"]["conflicts"] = []
        with self.assertRaises(ValueError):
            rescale.audit(r)

    def test_tamper(self):
        for key, path, value in (
            ("demo", ["result", "conflicts", 0, "0"], "-1/3"),
            ("flat", ["result", "cost"], 0),
            ("leading", ["result", "families", 0, "basis", 0, 0], "1"),
            ("demo", ["program", "equations", 0, 1], 42),
            ("control", ["destination", "flux", 0], 5),
            ("jump", ["drop", 0], "0"),
            ("jump", ["energy", 1], "123"),
        ):
            z = saved(key)
            part = z
            for k in path[:-1]:
                part = part[k]
            part[path[-1]] = value
            with self.assertRaises(ValueError):
                rescale.audit(z)


class Publication(unittest.TestCase):
    def test_certificates(self):
        for k in inputs():
            p = rescale_lean.certificate(saved(k))
            self.assertEqual(p, (EX / (k + ".lean")).read_text())
            self.assertIn("#print axioms FluxPath.falling", p)
            self.assertIn("#print axioms Rescale.drop", p)
            self.assertNotIn("sorry", p)
        self.assertEqual(
            rescale_lean.certificate(rescale.study(load("demo"))),
            rescale_lean.certificate(saved("demo")),
        )

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/rescale.json").read_text())
        self.assertEqual(rescale.replay(OUT / "jump.json"), z["results"]["jump"])
        self.assertEqual(saved("controls")["random"]["subsets"], 22157)

    def test_cli(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(rescale.main(["--audit", str(OUT / "demo.json")]), 0)
            self.assertEqual(rescale.main([str(EX / "demo.toml")]), 0)
            self.assertEqual(
                rescale.main(
                    ["--resume", str(OUT / "demo.json"), "--read", str(EX / "strict.toml")]
                ),
                0,
            )
        self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
        self.assertIn("Минимальная цена", out.getvalue())
        self.assertIn("противоречат", out.getvalue())
        ElementTree.parse(OUT / "trial.svg")
