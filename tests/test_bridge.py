"""Tests of shared shape discovery, factor bounds and symbolic pullback."""

import json
import random
import tomllib
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from unittest.mock import patch

from physics_cas import bridge, lab
from physics_cas.bridge_audit import reverse
from physics_cas.bridge_factor import solve, verify
from physics_cas.bridge_models import Map, read
from physics_cas.bridge_predict import compare, worst
from physics_cas.bridge_search import Fit, Law, join, optimum
from research.bridge_checks import ROOT, expanded, ppb, spec


class BridgeTests(unittest.TestCase):
    def test_independent_discovery(self):
        r = bridge.audit(bridge.study(spec("orbit")))
        self.assertNotIn("coefficient", r["input"])
        self.assertEqual(r["counts"]["combinations"], 31320)
        self.assertEqual(len(r["laws"]), 1)
        l = r["laws"][0]
        self.assertEqual((l["power"], l["exponent"], l["point"]), (2, -1, "1"))
        self.assertEqual(l["coefficient_unit"], [0, 0, 0, 0])
        self.assertEqual(
            [l["maps"][name]["expression"] for name in ("gravity", "electric")],
            ["G*M", "-K*Q*q*m^(-1)"],
        )
        self.assertEqual(l["transfer"]["hits"], 4)
        self.assertEqual(l["map_unit"], [3, -2, 0, 0])
        reduced, raw = bridge.export(r, 0, ["electric"], True)
        self.assertEqual(tomllib.loads(reduced)["parameters"], ["mu"])
        self.assertIn("K*Q*q", raw)
        with self.assertRaises(ValueError):
            bridge.export(r, 0, ["electric"])

    def test_ambiguity_and_probe(self):
        r = bridge.audit(bridge.study(spec("ambiguity")))
        self.assertEqual(len(r["laws"]), 4)
        self.assertEqual(
            {k: v["worst"] for k, v in r["plan"]["options"].items()},
            {"electric.both": 1, "electric.probe": 2, "electric.scaled": 4, "electric.source": 2},
        )
        result = bridge.audit(bridge.observe(r, ["electric.both=3"]))
        self.assertEqual(len(result["laws"]), 1)
        self.assertEqual(result["best"]["maps"]["gravity"]["expression"], "G*M")
        self.assertEqual(len(r["input"]["domain"][1]["probes"]), 4)
        with self.assertRaises(ValueError):
            bridge.observe(r, ["electric.both=3", "electric.both=3"])
        with self.assertRaises(ValueError):
            bridge.observe(r, ["electric.t1=3"])

    def test_synthetic_mixed_transfer_and_integrals(self):
        base = ROOT / "reports/bridge"
        r = bridge.audit(json.loads((base / "binary.json").read_text()))
        self.assertEqual(r["counts"]["combinations"], 4002840)
        self.assertEqual(len(r["laws"]), 1)
        l = r["laws"][0]
        self.assertEqual(l["transfer"]["hits"], 5)
        self.assertEqual(l["exponent"], -2)
        self.assertEqual([v["weights"] for v in l["combined"] if v["hits"] == 4], [[1, 1]])
        rows = l["combined"][-1]["rows"]
        self.assertEqual(rows["cancel"]["predicted"], "0")
        self.assertEqual(rows["reverse"]["predicted"], "-15/8")
        for name, source in zip(
            ("reduced", "pullback"), bridge.export(r, 0, ["gravity", "electric"]), strict=True
        ):
            exp = lab.experiment(tomllib.loads(source))
            self.assertEqual(exp.report["search"]["functional_rank"], 3)
            self.assertEqual(len(exp.integrals), 4)
            self.assertEqual((base / (name + ".json")).read_text(), lab.encode(exp.report))
            self.assertTrue(all(exp.flow.state.zero(exp.flow.derivative(i)) for i in exp.integrals))

    def test_envelope_against_all_combinations(self):
        gen = random.Random(310)

        def make(fits):
            return Law(1, 1, (), (), fits)

        for _ in range(100):
            groups = [
                [
                    Fit(
                        Map(((1, (i,)),), False),
                        Q(gen.randint(1, 10)),
                        Q(gen.randint(1, 10)),
                        "lo",
                        "hi",
                    )
                    for i in range(gen.randint(1, 6))
                ]
                for _ in range(gen.randint(1, 4))
            ]
            e = Q(gen.randint(0, 3), 5)
            all_laws = [make(fits) for fits in product(*groups)]
            minimum = min(l.loss for l in all_laws)
            expected = {l for l in all_laws if l.loss <= e}
            self.assertEqual(optimum(groups, make).loss, minimum)
            self.assertEqual({make(fits) for fits in join(groups, e)}, expected)
            self.assertEqual(reverse(groups, e), (minimum, len(expected)))

    def test_closed_signed_roots(self):
        self.assertEqual(compare((Q(-4), 2), (Q(-8), 3)), 0)
        self.assertEqual(compare((Q(-3), 2), (Q(-2), 1)), 1)
        self.assertEqual(worst([(Q(-5), Q(-4), 2), (Q(-8), Q(0), 3), (Q(-2), Q(0), 1)])["worst"], 3)

    def test_unit_change_and_rename(self):
        s = spec("orbit")
        for d in s["domain"]:
            d["variables"] = [f"var{i}" for i in range(len(d["variables"]))]
            # Change length unit; r scales as 2, G and K as 8 and v as 2.
            for row in d["train"] + d["test"]:
                for j, scale in ((1, 2), (2, 8), (-1, 2)):
                    row[j] = str(Q(row[j]) * scale)
        a, b = (bridge.study(t)["best"] for t in (s, spec("orbit")))
        for name in a["maps"]:
            self.assertEqual(a["maps"][name]["terms"], b["maps"][name]["terms"])
        self.assertEqual(a["point"], b["point"])

    def test_no_fit_and_zero(self):
        s = spec("orbit")
        s["domain"][0]["train"][0][-1] = "0"
        r = bridge.audit(bridge.study(s))
        self.assertEqual(r["laws"], [])
        self.assertIsNone(r["best"])
        with self.assertRaises(ValueError):
            bridge.certificate(r)
        self.assertIsNone(Map(((1, (-1,)),), False).evaluate([Q(0)]))
        self.assertIsNone(Map(((1, (1,)), (-1, (0,))), True).evaluate([Q(1)]))

    def test_spectroscopy_prior_and_test_split(self):
        a = bridge.audit(bridge.study(spec("lines")))
        b = bridge.audit(bridge.study(spec("exchange")))
        self.assertEqual((len(a["laws"]), len(b["laws"])), (18, 1))
        self.assertEqual(b["best"]["maps"]["lines"]["expression"], "1/(m^(-1) + M^(-1))")
        self.assertEqual(a["best"]["error"], b["best"]["error"])
        self.assertEqual(
            [k for k, v in b["laws"][0]["transfer"]["rows"].items() if v["frozen"]],
            ["lines.D28", "lines.H13", "lines.Mu12"],
        )
        strict = bridge.audit(bridge.study(spec("lines") | {"tolerance": "0"}))
        self.assertEqual(strict["laws"], [])
        self.assertEqual(strict["best"]["error"], a["best"]["error"])
        s = spec("lines")
        s["domain"][0]["test"] = []
        other = bridge.study(s)
        self.assertEqual(other["best"], a["best"])
        self.assertEqual(other["plan"], a["plan"])
        self.assertEqual(other["separation"]["ratio"], "1")

    def test_factor_nontrivial_cycle(self):
        # The sparse pattern has no complete 2 x 2 submatrix.
        raw = {
            "axis_unit": [0],
            "response_unit": [0],
            "separation": "train",
            "domain": [
                {
                    "name": "d",
                    "variables": ["u"],
                    "units": [[0]],
                    "train": [
                        ["a", "1", "1", "1"],
                        ["b", "2", "1", "2"],
                        ["c", "2", "2", "1"],
                        ["d", "3", "2", "3"],
                        ["e", "3", "3", "1"],
                        ["f", "1", "3", "5"],
                    ],
                }
            ],
        }
        p = read(raw)
        cert = solve(p)
        self.assertEqual((cert["degree"], cert["ratio"]), (3, "30"))
        for mutation in ({"ratio": "29"}, {"cycle": []}, {"degree": 4}):
            with self.assertRaises(ValueError):
                verify(p, cert | mutation)
        cert["powers"]["d.a"][0] = "0"
        with self.assertRaises(ValueError):
            verify(p, cert)

    def test_exact_threshold(self):
        s = spec("lines")
        cert = solve(read(s))
        self.assertEqual(cert["degree"], 2)
        self.assertEqual(ppb(cert), ["662421/500000", "1324843/1000000"])
        self.assertGreater(Q(expanded(s, 264)["ratio"]), 1)
        self.assertEqual(expanded(s, 265)["ratio"], "1")

    def test_audit_rejects_tampering_without_search(self):
        r = bridge.study(spec("lines"))
        with (
            patch("physics_cas.bridge_search.optimum", side_effect=AssertionError),
            patch("physics_cas.bridge_factor.solve", side_effect=AssertionError),
        ):
            bridge.audit(r)
        for key in ("laws", "profile", "plan", "separation"):
            trial = deepcopy(r)
            if key == "laws":
                trial[key].pop()
            elif key == "profile":
                trial[key][0][-1] += 1
            elif key == "plan":
                trial[key]["selected"] = "fabricated"
            else:
                trial[key]["cycle"].reverse()
                trial[key]["cycle"][0].reverse()
            with self.assertRaises(ValueError):
                bridge.audit(trial)

    def test_input_validation(self):
        for field, value in (
            ("order", True),
            ("power", 9),
            ("terms", 0),
            ("separation", "pooled"),
            ("tolerance", "1"),
            ("coefficient", [1]),
        ):
            with self.assertRaises(ValueError):
                read(spec("orbit") | {field: value})
        s = spec("orbit")
        s["domain"][0]["exchange"] = [["G", "M"]]
        with self.assertRaises(ValueError):
            read(s)
        s = spec("lines")
        s["domain"][0]["train"][0][-1] = ["-1", "1"]
        with self.assertRaises(ValueError):
            read(s)
