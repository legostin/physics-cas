"""Parameter symmetries, common-source reconstruction and exact follow-up design."""

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from physics_cas import calibrate, commands, orbit, orbit_lean, workflow
from physics_cas.contrast import dot
from physics_cas.orbit_design import split
from physics_cas.orbit_models import from_calibrate, parse
from physics_cas.orbit_resolution import error
from research.coherence_inputs import ROOT
from research.orbit_checks import LEAN, NAMES
from research.orbit_controls import controls, rows
from research.orbit_inputs import inputs

DATA = ROOT / "reports/orbit"
EX = ROOT / "examples/orbit"
FLOW = ROOT / "examples/workflow/orbit.toml"


def saved(name):
    return json.loads((DATA / (name + ".json")).read_text())


def simple(charge="y", a="2", b="1"):
    row = {"response": {"x": "1"}, "band": ["-10", "10"]}
    return {
        "coupled": {
            "table": {
                "channels": ["x", "y"],
                "observations": {"a": row | {"source": "A"}, "b": row | {"source": "B"}},
                "targets": {"goal": {"source": "A", "response": {"y": "1"}}},
            },
            "sources": {
                "A": {"charge": {"x": "0", "y": "0", charge: "1"}},
                "B": {"charge": {"x": "0", "y": "0"}},
            },
        },
        "exact": {"a": a, "b": b},
    }


class Symmetries(unittest.TestCase):
    def test_shear(self):
        r = orbit.study(inputs()["toy"])
        g = r["affine"]["initial"]["generators"][0]
        self.assertEqual(g["field"], {"t": "1", "y": "-x"})
        self.assertEqual(g["flow"]["target_change"], {"wanted": "-step*x"})
        self.assertEqual(g["flow"]["invariants"], {"x": "x", "y": "t*x + y"})
        self.assertEqual(r["affine"]["optimal"], [1])

    def test_quadratic_flow(self):
        g = orbit.study(inputs()["chain"])["affine"]["initial"]["generators"][0]
        self.assertEqual(g["flow"]["map"]["y"], "step**2/2 + step*x + y")

    def test_spin_brackets(self):
        r = orbit.study(inputs()["spin"])
        algebra = r["affine"]["initial"]
        self.assertEqual(algebra["dimension"], 3)
        self.assertEqual(
            [v["coefficients"] for v in algebra["brackets"]],
            [["0", "0", "-1"], ["0", "1", "0"], ["-1", "0", "0"]],
        )
        self.assertTrue(all("flow" not in g for g in algebra["generators"]))

    def test_discrete_ambiguity(self):
        r = orbit.study(inputs()["spin"])
        self.assertEqual(r["affine"]["with_probes"]["dimension"], 0)
        self.assertEqual(r["signs"]["with_probes"], [{"negate": ["x"], "changed": ["component"]}])
        self.assertFalse(any(v["protected"] for v in r["plans"]))

    def test_joint_signs(self):
        r = orbit.study(
            {"variables": ["x", "y"], "observations": {"p": "x*y"}, "targets": {"g": "x"}}
        )
        self.assertEqual(r["signs"]["initial"], [{"negate": ["x", "y"], "changed": ["g"]}])

    def test_step_name(self):
        r = orbit.study(
            {"variables": ["x", "step"], "observations": {"p": "x"}, "targets": {"g": "step"}}
        )
        self.assertEqual(r["affine"]["step"], "step_")

    def test_cost_and_acquisition(self):
        cfg = inputs()["toy"] | {"costs": {"aux": 2}}
        r = orbit.study(cfg)
        self.assertEqual(r["affine"]["optimal"], [0])
        for add in (["aux"], ["absent"], ["repeated", "repeated"], []):
            with self.assertRaises(ValueError):
                orbit.observe(r, {"add": add})
        s = orbit.observe(r, {"add": ["repeated"]})
        self.assertEqual(s["input"]["budget"], 0)
        self.assertIn("repeated", r["input"]["probes"])

    def test_reject_non_polynomial(self):
        for expr in ("1/x", "x/x", "x^9", "z+1", "x + 0.1"):
            with self.assertRaises(ValueError):
                parse(inputs()["toy"] | {"targets": {"g": expr}})

    def test_no_vacuous_proof(self):
        r = orbit.study(
            {"variables": ["x"], "observations": {"read": "x"}, "targets": {"g": "x^2"}}
        )
        with self.assertRaisesRegex(ValueError, "сертификата"):
            orbit_lean.certificate(r)


class CommonLaw(unittest.TestCase):
    def test_open_end(self):
        r = orbit.study(simple())
        self.assertEqual(
            r["inverse"]["ranges"]["goal"], [{"ends": ["0", None], "closed": [False, False]}]
        )
        self.assertEqual(
            orbit.observe(r, {"tested": {"goal": ["0", "0"]}})["inverse"]["status"], "refuted"
        )
        self.assertEqual(
            orbit.observe(r, {"tested": {"goal": ["1/100", "1/100"]}})["inverse"]["status"],
            "retained",
        )

    def test_equal_gains(self):
        r = orbit.study(simple(b="2"))
        self.assertEqual(
            r["inverse"]["ranges"]["goal"], [{"ends": ["0", "0"], "closed": [True, True]}]
        )
        self.assertEqual(split(parse(simple()), "A", (Q(4), Q(0)), Q(1))["denominator"], "1")

    def test_negative_gain(self):
        inv = orbit.study(simple("x", b="-1"))["inverse"]
        self.assertEqual(inv["gains"]["ratios"]["B"], "-1/2")
        self.assertEqual(inv["ranges"]["goal"][0]["ends"], [None, None])

    def test_wrong_sign(self):
        self.assertEqual(
            orbit.study(simple("x", a="1", b="2"))["inverse"]["status"], "incompatible"
        )

    def test_no_division(self):
        inv = orbit.study(simple(b="0"))["inverse"]
        self.assertEqual(inv["status"], "unresolved")
        self.assertEqual(inv["gains"]["reason"], "possibly_zero_source")

    def test_ratios_free(self):
        s = simple()
        s["coupled"]["table"]["observations"]["b"]["response"] = {"y": "1"}
        self.assertEqual(orbit.study(s)["inverse"]["gains"]["reason"], "free_ratio")

    def test_exact_inconsistent(self):
        s = simple()
        obs = s["coupled"]["table"]["observations"]
        obs["twin"] = obs["a"]
        s["exact"]["twin"] = "1"
        self.assertEqual(orbit.study(s)["inverse"]["status"], "incompatible")

    def test_cannot_open_twice(self):
        r = orbit.observe(orbit.study(simple()), {"tested": {"goal": ["1", "1"]}})
        with self.assertRaises(ValueError):
            orbit.observe(r, {"tested": {"goal": ["1", "1"]}})

    def test_invalid_bands(self):
        with self.assertRaises(ValueError):
            orbit.study(simple(a="11"))

    def test_fixed_centers_require_matching_evidence(self):
        s = simple()
        s.pop("exact")
        self.assertTrue(orbit.study(s)["minimax"]["fixed_centers"])
        s["coupled"]["table"]["observations"]["b"]["band"] = ["1", "2"]
        self.assertFalse(orbit.study(s)["minimax"]["fixed_centers"])

    def test_equal_source_laws_rejected(self):
        s = simple()
        src = s["coupled"]["sources"]
        src["B"] = src["A"]
        with self.assertRaises(ValueError):
            parse(s)

    def test_no_response_prior_as_action_prior(self):
        cfg = inputs()
        prior = calibrate.study(cfg["pair"] | {"bounds": {"q": ["-10", "10"]}})
        with self.assertRaises(ValueError):
            from_calibrate(prior, cfg["choices"])

    def test_compiled_actions(self):
        r = saved("materials")
        a, b = r["actions"]["alternatives"]
        self.assertEqual(a["first_order"]["action"]["gauge"], "1+(1/5)*phi/10^6")
        self.assertEqual(a["source_numerators"], b["source_numerators"])
        self.assertTrue(all(map(Q, a["source_numerators"].values())))
        self.assertEqual(Q(a["values"]["optical"]), -Q(b["values"]["optical"]))
        self.assertNotEqual(a["values"]["optical"], "0")
        self.assertFalse(a["outside_bands"] or b["outside_bands"])

    def test_invalid_action(self):
        s = saved("linked")["input"]
        for action in ({"kinetic": "0"}, {"gauge": "-1"}, {"energy": "phi^2"}):
            with self.assertRaises(ValueError):
                orbit.study(s | {"seed": s["seed"] | {"action": action}})

    def test_nonlinear_ambiguity_survives(self):
        r = saved("altered")
        self.assertEqual(r["affine"]["with_probes"]["dimension"], 0)
        a, b = r["persistent"]["optical"]["models"]
        self.assertNotEqual(a["denominator"], b["denominator"])
        self.assertEqual(r["persistent"]["optical"]["gap"], "1870")

    def test_all_conditional_certificates(self):
        for name in ("choices", "materials", "altered"):
            r = saved(name)
            a, b = rows(r["input"])
            t = r["input"]["coupled"]["table"]
            self.assertTrue(r["minimax"]["fixed_centers"])
            for plan in r["plans"]:
                cert = r["minimax"]["certificates"][plan["guarantees"]["optical"]]
                y = []
                for model in cert["realization"]["models"]:
                    d = list(map(Q, model["axis"]))
                    x = (*d, d[0] * Q(model["calibration"]["nuclear"]))
                    g = Q(model["universal"])
                    den = Q(model["denominator"])
                    self.assertGreater(den, 0)
                    self.assertEqual(dot(x, b["Earth"]) + g, 0)
                    self.assertEqual(dot(x, b["Sun"]) + g, den)
                    for k, v in t["observations"].items():
                        val = dot(x, a[k]) if v["source"] == "Sun" else 0
                        lo, hi = map(Q, v["band"])
                        self.assertTrue(lo <= val <= hi)
                    y.append(x)
                diff = tuple((x - z) / 2 for x, z in zip(*y, strict=True))
                for k in plan["add"]:
                    if t["probes"][k]["source"] == "Sun":
                        self.assertLessEqual(abs(dot(a[k], diff)), Q(t["probes"][k]["error"]))
                if plan["finite"]:
                    self.assertEqual(-diff[1], Q(plan["worst"]))
                else:
                    self.assertGreaterEqual(-diff[1], 1)


class Resolution(unittest.TestCase):
    def test_minimax_against_grid(self):
        for c in (-1, 0, 1):
            for a in (-1, 2):
                for eps in (Q(0), Q(1, 100), Q(1, 7), Q(1)):
                    r = error(Q(a), Q(3), Q(c), Q(3), Q(-1), Q(1), eps)
                    radius = Q(r["radius"])

                    def f(x, a=a, c=c):
                        return (a * x + 3) / (c * x + 3)

                    for i, j in combinations(range(-10, 11), 2):
                        x, y = Q(i, 10), Q(j, 10)
                        if abs(f(x) - f(y)) <= 2 * eps:
                            self.assertLessEqual((y - x) / 2, radius)

    def test_constant_response(self):
        result = error(*map(Q, [1, 3, 1, 3, -1, 1, 0]))
        self.assertEqual((result["threshold"], result["radius"]), ("0", "1"))

    def test_third_source(self):
        spans = {
            k: saved(k)["inverse"]["ranges"]["optical"][0]["ends"]
            for k in ("control", "normal", "before", "after")
        }
        self.assertEqual(spans["normal"], spans["control"])
        self.assertNotEqual(*spans["before"])
        self.assertEqual(*spans["after"])
        self.assertEqual(spans["after"], inputs()["reveal"]["tested"]["optical"])
        self.assertNotIn("seed", saved("after")["input"])

    def test_precision(self):
        coarse, fine = [
            saved(k)["inverse"]["resolution"]["optical"]["probes"]["labTi"]
            for k in ("before", "precise")
        ]
        self.assertEqual(coarse["threshold"], fine["threshold"])
        self.assertLess(Q(fine["radius"]), Q(coarse["radius"]))
        self.assertTrue(Q("0.00000289") < Q(fine["threshold"]) < Q("0.00000290"))


class Integration(unittest.TestCase):
    def test_controls(self):
        self.assertEqual(controls({k: saved(k) for k in NAMES}), saved("controls"))

    def test_workflow(self):
        prefix = workflow.run(FLOW, through="third")
        self.assertEqual(
            workflow.run(FLOW, prior=prefix), workflow.replay(ROOT / "reports/workflow/orbit.json")
        )

    def test_proofs(self):
        for name in LEAN:
            self.assertEqual(
                orbit_lean.certificate(saved(name)), (EX / (name + ".lean")).read_text()
            )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            p = Path(tmp) / "test.json"
            self.assertEqual(orbit.main([str(EX / "toy.toml"), "--json", str(p)]), 0)
            self.assertEqual(orbit.main(["--audit", str(p)]), 0)
            self.assertEqual(orbit.main(["--resume", str(p), "--read", str(EX / "open.toml")]), 0)
            self.assertTrue(commands.replay_one(p)["ok"])

    def test_modified(self):
        for key in ("affine", "signs", "functions", "plans"):
            r = saved("toy")
            r[key] = None
            with self.assertRaises(ValueError):
                orbit.audit(r)
