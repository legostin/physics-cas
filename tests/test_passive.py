"""Order bounds, hypothetical emitters, propagation, and forecast integrity."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import passive as api
from physics_cas.passive_lift import companion, encode, extend
from physics_cas.passive_models import Candidate, read
from physics_cas.passive_rank import windows
from physics_cas.passive_system import response
from physics_cas.passive_wave import refine, run, stable
from research.passive_inputs import EXAMPLES, dense, record, sensors


def signal(*ys, **kwargs):
    return {"series": {"x": list(map(str, ys))}, "error": "0", **kwargs}


def scalar(name="scalar", k="1"):
    return {"name": name, "limit": "3", "transition": [[k]], "sensors": {"x": [0, ["1"]]}}


def small():
    return signal(1, 2, -1, 1, 3, sinusoid=True, models=[scalar()])


class PassiveTests(unittest.TestCase):
    def test_three_by_three_dual(self):
        p = read(small())
        h = sp.Matrix([v for _, _, v in windows(p, (0, 1, 2))])
        self.assertNotEqual(h.det(), 0)
        # Exact reference via vertices of the inverse image of a cube.
        optimum = max(
            sum(map(abs, h.inv() * sp.Matrix(sign))) for sign in product((-1, 1), repeat=3)
        )
        r = api.audit(api.study(small()))["rank"]
        self.assertEqual(Q(r["trials"][0]["lower"]), Q(1 / optimum))
        self.assertEqual(r["dimension_at_least"], 3)
        tied = api.study(small() | {"error": str(1 / optimum)})
        self.assertEqual(tied["rank"]["trials"][0]["status"], "unresolved")

    def test_gaps(self):
        s = signal("?", 1, 2, "?", 4, 5, 6, shifts=[[0, 1, 2], [0, 3], [0, 8]])
        trials = api.study(s)["rank"]["trials"]
        self.assertEqual([r["windows"] for r in trials], [1, 2, 0])
        self.assertEqual(trials[2]["status"], "missing")
        with self.assertRaises(ValueError):
            api.study(s | {"sinusoid": True})

    def test_exact_sine(self):
        a, b = Q(1, 3), Q(1, 2)
        params = (a, b, Q(2), Q(1))
        values = run(params, 0, 16)[0]
        s = signal(
            *values[:12],
            sinusoid=True,
            shifts=[[0, 1, 3], [0, 2, 5], [0, 3, 4, 6]],
            tests=[["later", "x", 15, str(values[-1])]],
        )
        r = api.audit(api.study(s))
        self.assertEqual(r["wave"]["parameters"], list(map(str, params)))
        self.assertTrue(r["wave"]["tests"]["later"]["inside"])
        self.assertTrue(all(t["status"] == "dependent" for t in r["rank"]["trials"]))

    def test_rank_uses_both_channels(self):
        s = {"series": {"a": ["1", "0", "0", "1"], "b": ["0", "0", "1", "1"]}, "error": "0"}
        r = api.study(s)
        self.assertEqual(r["rank"]["dimension_at_least"], 3)
        for key, seq in s["series"].items():
            sub = api.study(s | {"series": {key: seq}})
            self.assertEqual(sub["rank"]["dimension_at_least"], 0)

    def test_stable_seed_and_zero(self):
        for s in [signal(0, 0, 0, 0), signal(1, 1, 1, 1), signal(1, 2, 4, 8), signal(3, 2, -3, 4)]:
            w = api.study(s | {"sinusoid": True})["wave"]
            self.assertTrue(stable(*map(Q, w["parameters"])))

    def test_noise_cannot_exclude_source(self):
        v = run([Q(2, 5), Q(3, 4), Q(1), Q(0)], 0, 12)[0]
        for phase in (1, -1):
            s = signal(
                *(x + Q(phase * (-1) ** i, 11) for i, x in enumerate(v)),
                error="1/11",
                shifts=[[0, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4, 5]],
            )
            r = api.study(s)
            self.assertTrue(all(Q(t["lower"]) <= Q(1, 11) for t in r["rank"]["trials"]))

    def test_bad_inputs(self):
        for bad in [
            {"error": "-1"},
            {"series": {}},
            {"series": {"x": ["?"]}},
            {"shifts": [[1, 2, 3]]},
            {"shifts": [[0, 1, 1]]},
            {"shifts": [[0, 1], [0, 1]]},
            {"sinusoid": 1},
            {"tests": [["seen", "x", 1, "?"]]},
            {"tests": [["a", "x", 5, "?"], ["b", "x", 5, "?"]]},
            {"models": [scalar(), scalar()]},
            {"models": [scalar() | {"limit": "0"}]},
            {"models": [scalar() | {"transition": [["1", "1"]]}]},
            {"lift": ["scalar", "other"]},
        ]:
            with self.subTest(keys=bad), self.assertRaises(ValueError):
                api.study(small() | bad)

    def test_joint_prediction(self):
        s = signal(
            0, error="1", models=[scalar()], tests=[["one", "x", 1, "2"], ["two", "x", 2, "-2"]]
        )
        m = api.study(s)["models"]["scalar"]
        self.assertTrue(all(i["overlap"] for i in m["predictions"].values()))
        self.assertEqual(m["joint"]["status"], "excluded")
        self.assertEqual(m["training"]["status"], "compatible")

    def test_calibration_outer_only(self):
        def run_with(e):
            return api.study(signal(1, 2, models=[scalar() | {"calibration": e}]))["models"][
                "scalar"
            ]

        self.assertEqual(run_with("1/100")["training"]["status"], "excluded")
        self.assertEqual(run_with("1/3")["training"]["status"], "unresolved")

    def test_propagation_padding(self):
        m = Candidate("decay", ((Q(-1, 2),),), {"x": (0, (Q(2),))}, Q(3), Q(1, 10), Q(1, 20))
        for k in range(5):
            (v,), e = response(m, "x", k)
            self.assertEqual(e, 3 * ((2 + Q(1, 20)) * Q(3, 5) ** k - abs(v)))
            for signs in product((-1, 1), repeat=k + 1):
                y = 2 + Q(signs[0], 20)
                for sign in signs[1:]:
                    y *= Q(-1, 2) + Q(sign, 10)
                self.assertLessEqual(3 * abs(y - v), e)

    def test_delays_and_origin(self):
        s = {"series": {"H": ["2", "4"], "L": ["1", "2"]}, "error": "0"}

        def delayed(h, l):
            cand = scalar(k="2") | {"sensors": {"H": [h, ["1"]], "L": [l, ["1"]]}}
            return api.study(s | {"models": [cand]})["models"]["scalar"]["training"]

        self.assertEqual(delayed(0, 1)["status"], "compatible")
        self.assertEqual(delayed(0, 1), delayed(2, 3))
        self.assertEqual(delayed(1, 0)["status"], "excluded")

    def test_invisible_state(self):
        m = scalar() | {"sensors": {"x": [0, ["0"]]}}
        s = signal(0, 0, models=[m], tests=[["probe", "x", 2, "?"]])
        result = api.audit(api.study(s))["models"]["scalar"]
        self.assertEqual(result["rank"], 0)
        self.assertEqual(result["predictions"]["probe"]["range"], ["0", "0"])

    def test_box_sensitive_map(self):
        b = scalar("weak") | {"sensors": {"x": [0, ["1/2"]]}}
        r = api.study(signal(1, 1, models=[scalar(), b]))
        self.assertEqual([i["covers_box"] for i in r["maps"]], [False, True])
        self.assertEqual(r["maps"][0]["map"], [["2"]])

    def test_lift_general(self):
        for a, b, c, d in [(3, 1, -2, 0), (2, 1, 1, 3), (2, -1, -1, 2)]:
            k = [[Q(a), Q(b)], [Q(c), Q(d)]]
            mat = companion(k, Q(1, 4))
            model = Candidate(
                "direct", mat, {"x": (2, (Q(1), Q(2), Q(3), Q(4)))}, Q(10), Q(0), Q(0)
            )
            ext, rec = extend(model, "indirect")
            self.assertEqual(ext.transition[0][1], 0)
            self.assertEqual(ext.transition[1][0], 0)
            T = sp.Matrix(rec["embedding"])
            for t in (0, 1, 2, 10, 24):
                u = response(model, "x", t)[0]
                v = response(ext, "x", t)[0]
                self.assertEqual(sp.Matrix([u]), sp.Matrix([v]) * T)
            self.assertEqual(encode(ext.transition), rec["transition"])

    def test_mediated(self):
        s = sensors(hidden=True)
        r = api.study(s)
        self.assertTrue(r["lift"]["symmetric"])
        self.assertEqual(r["lift"]["extra_pair"], ["-7/8", "9/16"])
        self.assertIn(("direct", "relay"), [(v["source"], v["target"]) for v in r["maps"]])
        self.assertEqual(r["models"]["relay"]["training"]["status"], "compatible")
        self.assertEqual(r["models"]["oneway"]["training"]["status"], "excluded")
        for pair in (["direct", "mixed"], ["unknown", "other"], ["separate", "other"]):
            with self.assertRaises(ValueError):
                api.study(s | {"lift": pair})

    def test_tampering(self):
        r = api.study(small())
        with (
            patch("physics_cas.passive_rank.maximize", side_effect=AssertionError),
            patch("physics_cas.passive_wave.search", side_effect=AssertionError),
            patch("physics_cas.repair_fit.optimize", side_effect=AssertionError),
        ):
            self.assertEqual(api.audit(r), r)
            for path in (
                ["rank", "trials", 0, "signs", 1, "point", 0],
                ["rank", "trials", 0, "lower"],
                ["wave", "upper"],
                ["models", "scalar", "training", "status"],
            ):
                bad = deepcopy(r)
                obj = bad
                for key in path[:-1]:
                    obj = obj[key]
                obj[path[-1]] = "999"
                with self.assertRaises(ValueError):
                    api.audit(bad)

    def test_forecast_locked(self):
        s = record(["NR"], 6, True)
        r = api.study(s)
        a = api.observe(r, ["NR12=100"])
        self.assertEqual(a["wave"]["parameters"], r["wave"]["parameters"])
        self.assertFalse(a["wave"]["tests"]["NR12"]["inside"])
        self.assertNotIn("inside", r["wave"]["tests"]["NR12"])
        for lines in (["NR12=?"], ["NR12=0", "NR12=0"], ["missing=1"]):
            with self.assertRaises(ValueError):
                api.observe(r, lines)

    def test_exact_time_halving(self):
        params = (Q(-1, 4), Q(1, 4), Q(3), Q(1))
        # sqrt(a+2 sqrt(b)) is irrational for this seed.
        coarse = run(params, 0, 8)[0]
        fine = run(refine(params, 4), 0, 32)[0][::4]
        self.assertTrue(all(abs(a - b) < Q(1, 10**9) for a, b in zip(coarse, fine, strict=True)))

    def test_full_resolution(self):
        s = dense()
        r = api.audit(api.study(s))["wave"]
        self.assertTrue(r["fine"]["future"]["inside"])
        self.assertEqual(r["fine"]["training"]["count"], 192)
        s["fine"]["series"]["NR"][193] = "3"
        w = api.study(s)["wave"]
        self.assertEqual(w["parameters"], r["parameters"])
        self.assertFalse(w["fine"]["future"]["inside"])
        s["fine"]["series"]["NR"][0] = "3"
        with self.assertRaises(ValueError):
            api.study(s)

    def test_real_data(self):
        for channels, d in [(["NR"], Q(97, 1000)), (["H", "L"], Q(1, 5))]:
            r = api.study(record(channels, 0))
            k = r["rank"]["best"]["2"]
            self.assertGreater(Q(r["rank"]["trials"][k]["lower"]), d)
            self.assertIn("Passive.dependence", api.certificate(r))

    def test_cli(self):
        with (
            tempfile.TemporaryDirectory() as temp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            p = Path(temp) / "model.json"
            self.assertEqual(api.main([str(EXAMPLES / "blind.toml"), "--json", str(p)]), 0)
            self.assertEqual(api.main(["--replay", str(p)]), 0)
            self.assertEqual(api.main(["--audit", str(p)]), 0)
            with self.assertRaises(SystemExit):
                api.main(["--resume", str(p), "--read", "NR12=0", "--json", str(p)])
            obj = json.loads(p.read_text())
            obj["wave"]["upper"] = "0"
            p.write_text(json.dumps(obj))
            self.assertEqual(api.main(["--audit", str(p)]), 1)
            self.assertEqual(api.main(["--replay", str(p)]), 1)
