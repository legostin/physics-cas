"""Uncertain source sensitivities, nonlinear ambiguity and joint inference."""

import contextlib
import io
import json
import tempfile
import tomllib
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import sympy as sp

from physics_cas import lab, orbit, orbit_lean, workflow
from physics_cas.orbit_models import parse
from physics_cas.orbit_profile import fractional
from research.coherence_inputs import ROOT
from research.sourcefit_checks import FLOW, LEAN
from research.sourcefit_controls import controls, extent
from research.sourcefit_inputs import inputs, offset, toy
from tests.test_remeasure import contains

DATA = ROOT / "reports/sourcefit"
EX = ROOT / "examples/sourcefit"


def saved(k):
    return json.loads((DATA / (k + ".json")).read_text())


def banded(c):
    s = toy(c)
    del s["exact"]
    return s | {"bands": {}}


class ReleasedSourceTests(unittest.TestCase):
    def test_inverse_hole(self):
        r = orbit.study(toy(5))["inverse"]
        self.assertEqual(extent(r["ranges"]["clock@offset"]), (6, 6))
        for k, positive in (("clock", "3"), ("offset", "0")):
            spans = r["ranges"]["clock"] if k == "clock" else r["parameters"]["outer"][k]
            self.assertEqual(len(spans), 2)
            self.assertEqual(spans[1]["ends"][0], positive)
            self.assertFalse(contains(spans, 0))
            self.assertTrue(contains(spans, Q(3 if positive == "3" else 1, 1)))
        self.assertEqual(r["parameters"]["exact"], ["offset"])

    def test_zero_product(self):
        for s, label in ((toy(2), "inverse"), (banded(2), "intervals")):
            r = orbit.study(s)[label]
            self.assertEqual(extent(r["parameters"]["inner"]["offset"]), (-2, 2))
            self.assertEqual(r["parameters"]["exact"], ["offset"])
            self.assertEqual(extent(r.get("ranges", r.get("inner"))["clock@offset"]), (0, 0))

    def test_free_face_is_not_the_model_default(self):
        r = orbit.study(banded(2))["intervals"]
        profiles = [
            v["profiles"]["offset"] for v in r["sources"]["A"]["branches"] if "profiles" in v
        ]
        self.assertTrue(any("free_model" in v for v in profiles))

    def test_missing_branch_is_not_a_proof(self):
        r = orbit.study(banded(5))["intervals"]
        self.assertTrue(contains(r["parameters"]["outer"]["offset"], Q(1, 100)))
        self.assertFalse(contains(r["parameters"]["outer"]["offset"], 0))
        self.assertNotIn("offset", r["parameters"]["exact"])

    def test_clock_anchor_and_conflict(self):
        r = orbit.study(toy(5))
        a = orbit.observe(r, inputs()["read"])["inverse"]
        self.assertEqual(extent(a["conditional"]["inner"]["offset"]), (Q(3, 2), Q(3, 2)))
        self.assertEqual(
            orbit.observe(r, {"tested": {"clock": ["0", "0"]}})["inverse"]["status"], "refuted"
        )

    def test_anchor_pins_shift_at_zero_product(self):
        r = orbit.observe(orbit.study(toy(2)), inputs()["read"])["inverse"]
        self.assertEqual(extent(r["conditional"]["outer"]["offset"]), (0, 0))

    def test_joint_is_stronger_than_marginals(self):
        r = orbit.study(toy(5))
        t = {"clock": ["4", "4"], "clock@offset": ["5", "5"]}
        self.assertEqual(orbit.observe(r, {"tested": t})["inverse"]["status"], "refuted")
        s = toy(5)
        s["coupled"]["table"]["targets"]["other"] = {"response": {"y": "2"}, "source": "B"}
        r = orbit.study(s)
        for k, x in (("clock", "4"), ("other", "9")):
            self.assertTrue(contains(r["inverse"]["ranges"][k], Q(x)))
        bad = {"clock": ["4", "4"], "other": ["9", "9"]}
        self.assertEqual(orbit.observe(r, {"tested": bad})["inverse"]["status"], "refuted")

    def test_affine_prior(self):
        s = toy(5)
        s["release"]["offset"]["range"] = ["1/2", "3"]
        r = orbit.study(s)["inverse"]
        self.assertEqual(extent(r["ranges"]["clock"]), (2, 12))
        self.assertEqual(extent(r["parameters"]["outer"]["offset"]), (Q(1, 2), 3))
        self.assertEqual(extent(r["ranges"]["clock@offset"]), (6, 6))

    def test_nonunit_driver_and_target(self):
        s = toy(5)
        s["release"]["offset"]["driver"]["y"] = "-2"
        s["release"]["offset"]["sources"]["C"] = "3/2"
        s["coupled"]["table"]["targets"]["clock"]["response"]["y"] = "5"
        r = orbit.study(s)["inverse"]
        self.assertEqual(extent(r["ranges"]["clock@offset"]), (-10, -10))

    def test_nondiagonal_driver(self):
        s = toy(5)
        s["release"]["offset"]["driver"]["x"] = "1"
        r = orbit.study(s)
        self.assertNotIn("clock@offset", r["functions"])
        self.assertEqual(extent(r["inverse"]["ranges"]["A#offset"]), (6, 6))
        self.assertIn("OrbitLaw.normalize", orbit_lean.certificate(r))

    def test_identical_perturbation_confounded_with_universal(self):
        s = toy(2)
        s["release"]["offset"]["sources"] = {k: "1" for k in "ABC"}
        r = orbit.study(s)
        self.assertEqual(extent(r["inverse"]["parameters"]["outer"]["offset"]), (-2, 2))
        self.assertTrue(any(Q(v["universal"]) for v in r["release"]["directions"]))

    def test_no_material_information(self):
        s = banded(5)
        for v in s["coupled"]["table"]["observations"].values():
            v["band"] = ["-1", "1"]
        r = orbit.study(s)["intervals"]
        self.assertEqual(extent(r["parameters"]["inner"]["offset"]), (-2, 2))
        self.assertTrue(r["sources"]["A"]["zero_model"])

    def test_vanishing_reference(self):
        s = banded(5)
        s["coupled"]["table"]["observations"]["a"]["band"] = ["0", "0"]
        r = orbit.study(s)["intervals"]
        self.assertTrue(r["sources"]["A"]["requires_zero_case"])
        self.assertEqual(extent(r["inner"]["clock@offset"]), (0, 0))
        self.assertTrue(contains(r["parameters"]["outer"]["offset"], Q(-1)))

    def test_open_face_at_D_zero(self):
        # x=1, 0 < D <= 1, z=D. Here z/x=0 is only a limit.
        rows = [
            ((1, 0, 0), 1),
            ((-1, 0, 0), -1),
            ((0, 0, -1), 0),
            ((0, 0, 1), 1),
            ((0, 1, -1), 0),
            ((0, -1, 1), 0),
        ]
        rows = [(tuple(map(Q, a)), Q(b)) for a, b in rows]
        r, _ = fractional(rows, (Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)), None)
        self.assertEqual(
            r["perspective"]["interval"], {"ends": ["0", "1"], "closed": [False, True]}
        )

    def test_negative_and_zero_drivers_against_grid(self):
        for y, t in product((-3, 0, 4), (-2, -1, 0, 1, 2)):
            # x=1, g=10, y=y, t=t, signals 10, 11 and 10+t*y.
            s = banded(5)
            for k, v in zip("abc", (10, 11, 10 + t * y), strict=True):
                s["coupled"]["table"]["observations"][k]["band"] = [str(v - 1), str(v + 1)]
            r = orbit.study(s | {"tested": {"clock": [str(10 * y)] * 2}})["intervals"]
            self.assertNotEqual(r["status"], "refuted")
            for f in ("parameters", "conditional"):
                self.assertTrue(contains(r[f]["outer"]["offset"], Q(t)))
            self.assertTrue(contains(r["outer"]["clock@offset"], Q(10 * t * y)))

    def test_bad_inputs(self):
        base = toy(5)
        for invalid in (
            None,
            {},
            {"x": {}},
            {"x": offset("y", {"C": "1"})},
            {"offset": offset("other", {"C": "1"})},
            {"offset": offset("x", {"X": "1"})},
            {"offset": offset("x", {"C": "0"})},
            {"offset": offset("x", {"C": "1"}, "0")},
        ):
            with self.subTest(spec=invalid), self.assertRaises(ValueError):
                orbit.study(base | {"release": invalid})

    def test_reject_parameter_redefinition(self):
        r = orbit.study(toy(5))
        with self.assertRaises(ValueError):
            orbit.observe(r, {"release": toy(2)["release"]})
        with self.assertRaises(ValueError):
            orbit.observe(r, {"more": {"c": "2"}})
        with self.assertRaises(ValueError):
            orbit.observe(r, {"more": {}})

    def test_structure_survives_hiding_the_values(self):
        a = orbit.study(toy(5))["release"]
        b = orbit.study(toy(2))["release"]
        self.assertEqual(a, b)
        self.assertNotEqual(
            orbit.study(toy(2))["inverse"]["ranges"], orbit.study(toy(5))["inverse"]["ranges"]
        )


class Integration(unittest.TestCase):
    def test_saved_inputs(self):
        for key, spec in inputs().items():
            self.assertEqual(tomllib.loads((EX / (key + ".toml")).read_text()), spec)

    def test_seven_and_fourth(self):
        r = saved("plan")
        self.assertEqual(r["release"]["design"]["optimal"], [["auxTi"]])
        self.assertEqual(
            {tuple(x["add"]): x["remaining"] for x in r["release"]["design"]["plans"]},
            {(): 2, ("auxTi",): 1, ("cloneTi",): 2},
        )
        self.assertEqual(
            saved("separate")["inverse"]["parameters"]["inner"]["solar"][0]["ends"], ["0", "0"]
        )
        self.assertEqual(
            saved("anchored")["inverse"]["conditional"]["inner"]["solar"][0]["ends"],
            ["-1/10000", "1/10000"],
        )

    def test_reweight(self):
        s = deepcopy(saved("plan")["input"])
        s["release"]["matter"]["sources"]["Sun"] = "3"
        p = parse(s)
        self.assertEqual(len(p.combinations), 1)
        c = next(iter(p.combinations.values()))
        self.assertEqual(c["weights"], {"matter": "3", "solar": "1"})

    def test_structure_changes_when_reference_changed(self):
        s = saved("plan")["input"]
        s["release"]["matter"]["sources"]["Aux"] = "1"
        p = orbit.study(s)
        self.assertEqual(p["release"]["design"]["optimal"], [[]])

    def test_non_affine_motion_replaced(self):
        r = saved("ideal")
        self.assertEqual(r["affine"]["with_probes"]["dimension"], 0)
        [h] = r["release"]["directions"]
        self.assertEqual(h["response"], {"optical": "1"})
        self.assertEqual(h["source_change"], {})
        self.assertEqual(h["ratios"]["solar"]["denominator"], "-1")
        p = parse(r["input"])
        q, alpha, e, delta, _g, nuclear, solar = p.variables
        u = sp.Symbol("u")
        sub = {
            alpha: alpha - u,
            delta: delta - Q(7, 85) * u,
            e: e + Q(54, 55) * u,
            nuclear: nuclear - 55 * u / q,
            solar: solar * alpha / (alpha - u),
        }
        for k in (*p.observations, *p.probes, "optical@solar"):
            f = p.functions[k]
            self.assertEqual(sp.cancel(f.xreplace(sub) - f), 0)

    def test_full_budget_is_enforced(self):
        r = saved("copy")
        with self.assertRaisesRegex(ValueError, "бюджет"):
            orbit.observe(r, inputs()["diverse_read"])

    def test_new_intervals(self):
        r = saved("published")
        reading = {"more": {"labTi": ["1", "2"]}}
        t = orbit.observe(r, reading)
        self.assertIn("labTi", t["release"]["measured"])
        with self.assertRaises(ValueError):
            orbit.observe(t, reading)
        with self.assertRaises(ValueError):
            orbit.observe(r, {"more": {"labTi": ["0", "421"]}})

    def test_survey_no_assumption_on_sign(self):
        r = saved("survey")
        self.assertEqual(r["release"]["shifts"]["solar"]["center"], "0")
        self.assertTrue(r["intervals"]["laws"]["optical@solar"][0]["safe"])
        self.assertNotIn("optical", r["intervals"]["laws"])
        self.assertGreater(extent(r["intervals"]["parameters"]["outer"]["solar"])[0], 0)
        self.assertEqual(r["intervals"]["parameters"]["exact"], ["nuclear"])

    def test_zero_alternative_and_data(self):
        r = saved("published")["intervals"]
        self.assertTrue(r["sources"]["Sun"]["zero_model"])
        self.assertEqual(r["parameters"]["exact"], ["nuclear", "solar"])
        self.assertEqual(extent(r["parameters"]["inner"]["solar"]), (-Q(1, 10000), Q(1, 10000)))

    def test_workflow_and_controls(self):
        result = workflow.run(FLOW)
        self.assertEqual(lab.encode(result), (ROOT / "reports/workflow/sourcefit.json").read_text())
        self.assertEqual(controls(result["results"]), saved("controls"))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            p = Path(tmp) / "test.json"
            self.assertEqual(orbit.main([str(EX / "separated.toml"), "--json", str(p)]), 0)
            self.assertEqual(orbit.main(["--audit", str(p)]), 0)
            self.assertEqual(orbit.main(["--resume", str(p), "--read", str(EX / "read.toml")]), 0)
            self.assertEqual(
                orbit.main(
                    ["--resume", str(DATA / "ordinary.json"), "--read", str(EX / "free.toml")]
                ),
                0,
            )

    def test_reject_modifications(self):
        bad = saved("separated")
        bad["inverse"]["parameters"]["outer"]["offset"][0]["closed"][1] = True
        with self.assertRaisesRegex(ValueError, "воспроизводится"):
            orbit.audit(bad)

    def test_certificates(self):
        for name in LEAN:
            self.assertEqual(
                orbit_lean.certificate(saved(name)), (EX / (name + ".lean")).read_text()
            )
