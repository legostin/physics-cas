"""Independent tests of measurement relations and scalar response charts."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

import sympy as sp

from physics_cas import exchange
from physics_cas.bands import Band, Region, Unbounded
from physics_cas.identities import Unresolved
from research.exchange_checks import EXAMPLES, controls, crossed, extended, sample

REPORTS = EXAMPLES.parents[1] / "reports/exchange"


def read(source, row, lo, hi=None):
    return {
        "source": source,
        "response": {k: str(v) for k, v in row.items()},
        "band": [str(lo), str(lo if hi is None else hi)],
    }


def solve(data):
    return exchange.experiment(data).report


class ExchangeTests(unittest.TestCase):
    def test_published(self):
        for name in ("solar", "crossed", "extended"):
            run = exchange.replay(REPORTS / f"{name}.json")
            self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())
        self.assertEqual(
            controls(solve(sample("solar"))), json.loads((REPORTS / "controls.json").read_text())
        )

    def test_cli_replay_and_tampering(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(io.StringIO()) as out,
            redirect_stderr(io.StringIO()),
        ):
            report = Path(tmp) / "test.json"
            source = Path(tmp) / "test.lean"
            cli = exchange.main
            self.assertEqual(
                cli([str(EXAMPLES / "solar.toml"), "--json", str(report), "--emit", str(source)]), 0
            )
            self.assertEqual(cli(["--replay", str(report)]), 0)
            self.assertIn("REPRODUCED", out.getvalue())
            self.assertEqual(source.read_text(), (EXAMPLES / "solar.lean").read_text())
            data = json.loads(report.read_text())
            data["shared"]["relations"][0]["products"][0][-1] *= -1
            report.write_text(json.dumps(data))
            self.assertEqual(cli(["--replay", str(report)]), 1)

    def test_solar_clock_sign_and_units(self):
        r = solve(sample("solar"))
        self.assertEqual(r["rows"]["be_al"], ["-513/100", "-493/500"])
        self.assertEqual(r["rows"]["k_alpha"], ["0", "-1"])
        (law,) = r["independent"]["Sun"]["relations"]
        self.assertEqual(law["coefficients"], {"be_al": 500, "k_alpha": -493, "k_q": -2565})
        self.assertTrue(law["contains_zero"])
        self.assertTrue(all(x == "0" for x in r["shared"]["strengths"].values()))
        optical = r["forecasts"]["optical"]
        self.assertEqual(optical["local"]["bounds"], [None, None])
        self.assertEqual(optical["linked"]["bounds"], ["-715575/6184", "4880775/43288"])
        self.assertEqual(optical["linked"]["lower"]["ratios"]["Sun"], "5/4")

    def test_third_channel(self):
        r = solve(extended())
        self.assertEqual(r["forecasts"]["quark"]["local"]["direction"], ["-1", "0", "-513/100"])
        self.assertEqual(r["independent"]["Sun"]["relations"], [])
        self.assertEqual(
            r["shared"]["relations"][0]["products"],
            [
                ["be_ti", "k_alpha", 950],
                ["be_ti", "k_q", 1650],
                ["ti_pt", "k_alpha", -773],
                ["ti_pt", "k_q", -3560],
            ],
        )

    def test_minimal_relations_and_incompatible_source(self):
        data = {
            "channels": ["x", "y"],
            "observations": {
                "a": read("A", {"x": 1}, 1),
                "b": read("A", {"x": 2}, 3),
                "c": read("A", {"y": 1}, 0),
                "d": read("A", {"x": 1, "y": 1}, 1),
                "e": read("A", {"x": 0}, 0),
            },
            "forecasts": {"next": {"source": "A", "response": {"x": "1"}}},
        }
        r = solve(data)
        self.assertFalse(r["independent"]["A"]["feasible"])
        self.assertFalse(r["shared"]["feasible"])
        self.assertIn("contradiction", r["forecasts"]["next"]["local"])
        laws = r["independent"]["A"]["relations"]
        self.assertEqual(
            {tuple(law["coefficients"]) for law in laws},
            {("e",), ("a", "b"), ("a", "c", "d"), ("b", "c", "d")},
        )
        self.assertEqual(sum(not law["contains_zero"] for law in laws), 2)

    def test_signed_and_zero_sources(self):
        data = {
            "channels": ["x"],
            "observations": {
                "a": read("a", {"x": 1}, 3),
                "b": read("b", {"x": 1}, -5),
                "c": read("c", {"x": 1}, 0),
            },
            "ratios": {"a": ["1", "1"], "b": ["1", "2"], "c": ["1", "3"]},
        }
        r = solve(data)
        self.assertTrue(r["shared"]["feasible"])
        self.assertEqual(r["shared"]["branches"][-1]["signs"], {"a": 1, "b": -1})
        self.assertEqual(r["shared"]["strengths"]["c"], "0")
        self.assertFalse(r["linked"]["feasible"])

    def test_pairwise_fits_do_not_imply_global_fit(self):
        # x=y, y=z, x=-z, with all three anchors forced nonzero.
        obs = {}
        for s, x, y, k in [("A", "x", "y", 1), ("B", "y", "z", 1), ("C", "x", "z", -1)]:
            obs[s + x] = read(s, {x: 1}, 1)
            obs[s + y] = read(s, {y: 1}, k)

        def run(omit):
            return solve(
                {
                    "channels": ["x", "y", "z"],
                    "observations": {k: v for k, v in obs.items() if k[0] != omit},
                }
            )["shared"]

        self.assertTrue(all(run(s)["feasible"] for s in "ABC"))
        result = run(None)
        self.assertFalse(result["feasible"])
        self.assertFalse(result["relations"])
        self.assertEqual(len(result["branches"]), 4)

    def test_threshold_and_common_vertex(self):
        for e in [F(1, 2) - F(1, 10**10), F(1, 2), F(1, 2) + F(1, 10**10)]:
            shared = solve(crossed(e))["shared"]
            self.assertEqual(shared["feasible"], e >= F(1, 2))
            self.assertEqual(F(shared["relations"][0]["residual"][0]), 1 - 2 * e)

    def test_random_boxes_against_determinant(self):
        rng = Random(448)
        for _ in range(64):
            data = sample("crossed")
            bounds = []
            for name in ("ax", "ay", "bx", "by"):
                pair = sorted(rng.randint(-5, 5) for _ in range(2))
                bounds.append(pair)
                data["observations"][name]["band"] = list(map(str, pair))
            det = [x * v - y * u for x, y, u, v in product(*bounds)]
            shared = solve(data)["shared"]
            self.assertEqual(shared["feasible"], min(det) <= 0 <= max(det))
            self.assertEqual(shared["relations"][0]["residual"], [str(min(det)), str(max(det))])

    def test_three_linked_sources_with_nonzero_centers(self):
        data = {
            "channels": ["x"],
            "observations": {
                "a": read("A", {"x": 1}, 2, 5),
                "b": read("B", {"x": 1}, 9, 12),
                "c": read("C", {"x": 1}, 1, 4),
            },
            "ratios": {"A": ["1", "1"], "B": ["2", "3"], "C": ["1/2", "1"]},
            "forecasts": {s: {"source": s, "response": {"x": "1"}} for s in "ABC"},
        }
        r = solve(data)["forecasts"]
        self.assertEqual(r["A"]["linked"]["bounds"], ["3", "5"])
        self.assertEqual(r["B"]["linked"]["bounds"], ["9", "12"])
        self.assertEqual(r["C"]["linked"]["bounds"], ["3/2", "4"])
        data["observations"]["c"]["band"] = ["0", "1"]
        self.assertFalse(solve(data)["linked"]["feasible"])

    def test_frame_reversal_and_nonzero_anchor(self):
        data = sample("solar")
        data["models"]["reverse"] = {
            "action": {"anchor": "2", "kinetic": "4", "gauge": "4*(1+2*(phi-2)/10^6)"},
            "constants": {"q": "1-2*(phi-2)/10^6"},
            "masses": {"Earth": "1-(phi-2)/10^6", "Sun": "1-6*(phi-2)/(5*10^6)"},
        }
        models = solve(data)["models"]
        self.assertEqual(models["reverse"]["predictions"], models["direct"]["predictions"])
        self.assertEqual(models["reverse"]["outside_ratios"], [])
        self.assertEqual(models["direct"]["predictions"]["k_alpha"], "-6/5")
        self.assertEqual(models["steeper"]["outside_bands"], ["ti_pt"])
        data["models"]["reverse"]["masses"]["Earth"] = "1"
        self.assertEqual(solve(data)["models"]["reverse"]["outside_ratios"], ["Sun"])

    def test_bad_input(self):
        for path, value in [
            ("observations.ti_pt.band", [0, 1]),
            ("channels", ["a", "a"]),
            ("forecasts.optical.omit", ["unknown"]),
            ("observations.k_q.clock", {"bad": "1"}),
            ("models.direct.action.gauge", "-2"),
            ("models.direct.action.energy", "phi^2"),
            ("models.direct.constants.q", "phi/phi"),
            ("models.direct.constants.alpha", "1"),
            ("models.direct.masses.Sun", "0"),
            ("models.direct.action.kinetic", "0"),
            ("ratios.Earth", ["2", "2"]),
            ("ratios.Sun", ["0", "2"]),
            ("ratios.Moon", ["1", "1"]),
            ("observations.k_alpha.clock", {"alpha": "__import__('os')"}),
        ]:
            data = sample("solar")
            obj = data
            parts = path.split(".")
            for key in parts[:-1]:
                obj = obj[key]
            obj[parts[-1]] = value
            with self.subTest(path=path), self.assertRaises((TypeError, ValueError)):
                solve(data)

    def test_cuts(self):
        region = Region(2, [Band((1, 0), 0, 1)], cuts=[((1, 1), 4), ((0, -1), 0)])
        self.assertEqual(region.project((0, 1)).hi.value, 4)
        with self.assertRaises(ArithmeticError):
            region.check_point((1, 4))
        self.assertTrue(Region(1, [], cuts=[((1,), 2), ((-1,), -3)]).contradiction)
        open_ray = Region(2, (), cuts=[((1, 0), sp.Integer(2))])
        with self.assertRaises(Unresolved):
            open_ray.project((1, 0))
        self.assertIsInstance(open_ray.project((0, 1)), Unbounded)
        with self.assertRaises(ValueError):
            Region(1, [], cuts=[((1, 2), 0)])
