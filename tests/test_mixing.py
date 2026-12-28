import io
import json
import math
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from random import Random

from physics_cas import commands, hierarchy, lab, mixing, mixing_lean, workflow
from physics_cas import mixing_cover as cuts
from physics_cas.mixing_bounds import Turn, domain, rows, scenario
from physics_cas.mixing_wave import Wave
from research.mixing_checks import KEYS, PROOFS, validate
from research.mixing_figure import figure
from research.mixing_inputs import FLOW, ROOT, load

EX = ROOT / "examples/mixing"
OUT = ROOT / "reports/mixing"


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1) ** j * v * det([r[:j] + r[j + 1 :] for r in a[1:]]) for j, v in enumerate(a[0]))


class LocalBounds(unittest.TestCase):
    def test_turn(self):
        t, turn, _, _, _ = scenario(load("calibration"))
        self.assertEqual(turn.p, Q("13.019") / Q("46.7"))
        self.assertEqual(turn.q, Q("4.735") / Q("25.2"))
        self.assertEqual(turn.gap, (Q("24.4") * Q("13.019") + Q("46.7") * Q("4.735")) / Q("71.1"))
        rev = [cuts.Row(r.t, r.width, -r.y, -r.side, r.group) for r in t]
        self.assertEqual(turn, Turn.load(rev, [0, 1, 2]))

    def test_bad_turns(self):
        t = rows(load("calibration")["data"])
        for ids in [[0, 1, 3, 4], [0, 1, 1], [0, 1, 5], [0, 2, 1], [False, 1, 2], [0, -1, 2]]:
            with self.assertRaises(ValueError):
                Turn.load(t, ids)

    def test_speed_and_no_upper(self):
        turn = Turn(Q(1), Q(1), Q(1), Q(1), Q(1))
        self.assertEqual(domain(turn, Q(10), Q(0))["by"], "speed")
        self.assertNotIn("box", domain(turn, Q(100), Q(2)))
        self.assertEqual(domain(turn, Q(100), Q(2))["status"], "unresolved")
        self.assertEqual(mixing.study(load("small"))["status"], "refuted")

    def test_product(self):
        z = Turn(Q(1, 10), Q(1, 10), Q(1), Q(1), Q(5))
        self.assertEqual(domain(z, Q(10), Q(1))["by"], "product")

    def test_domains(self):
        for k in ("period", "tolerance", "calibration"):
            m = scenario(load(k))[-1]["mixPPP"]
            u, U, v, V = map(Q, m["box"])
            self.assertLessEqual(v, Q(m["ratio"]) * u)
            self.assertLessEqual(Q(m["product"]), V * u)
            self.assertLessEqual(Q(m["product"]), U * U * Q(m["ratio"]))

    def test_hierarchy(self):
        s = load("small")
        p = hierarchy.study(
            {"data": s["data"]["observations"], "jump": "free", "losses": 0, "law": s["law"]}
        )
        a = mixing.generate(p, {"select": s["data"]["select"], "turn": s["turn"]})
        self.assertEqual(a, mixing.study(s))
        p["input"]["losses"] = 1
        with self.assertRaises(ValueError):
            mixing.generate(p, {"select": s["data"]["select"], "turn": s["turn"]})


class Matrices(unittest.TestCase):
    def test_schur(self):
        rng = Random(154)
        cases = set()
        for _ in range(400):
            x = [[rng.randint(-8, 8) for _ in range(4)] for _ in range(4)]
            m = [[sum(r[i] * r[j] for r in x) for j in range(4)] for i in range(4)]
            m[2][2] -= rng.randint(0, 65)
            g = [
                m[i][j]
                for i, j in [
                    (0, 0),
                    (0, 1),
                    (1, 1),
                    (2, 2),
                    (2, 3),
                    (3, 3),
                    (0, 2),
                    (0, 3),
                    (1, 2),
                    (1, 3),
                ]
            ]
            ans = all(det([r[:k] for r in m[:k]]) > 0 for k in range(1, 5))
            self.assertEqual(cuts.positive(*g), ans)
            cases.add(ans)
        self.assertEqual(cases, {True, False})

    def test_singular(self):
        for x in (0, -1):
            self.assertFalse(cuts.positive(1, 0, 1, 1, 0, x, 0, 0, 0, 0))

    def test_polygons(self):
        for n in (2, 3, 7, 32, 63):
            for j in range(151):
                angle = j * math.pi / 150
                z = math.cos(angle)
                t = math.sin(angle)
                support = max((p * z + q * t) / r for p, q, r in cuts.polygon(n))
                self.assertGreaterEqual(support, 1 - 1e-13)
        for n in (True, 0, 1, 513):
            with self.assertRaises(ValueError):
                cuts.polygon(n)

    def test_shapes(self):
        box = (Q(1), Q(2), Q(3), Q(4))
        self.assertEqual(len(cuts.leaves(box, [-2, -1, 0, 1, 0], 2)), 3)
        for tree in ([], [True], [-1, 0], [0, 0], [-3, 0, 0], [1], [-1] * 49 + [0] * 50):
            with self.assertRaises(ValueError):
                cuts.leaves(box, tree, 1)
        with self.assertRaises(ValueError):
            cuts.leaves(box, [0], 2)

    def test_balance(self):
        t = rows(load("period")["data"])
        w = cuts.balance(t, [1, 41, -25, -20, 9, 0], 0, 5)
        self.assertEqual(sum(w), 0)
        self.assertEqual(sum(a * b.t for a, b in zip(w, t, strict=True)), 0)
        self.assertEqual(cuts.cost(t, w, Q(0), Q(0)) - cuts.cost(t, w, Q(0), Q(1)), abs(w[5]))
        with self.assertRaises(ValueError):
            cuts.cost(t, w, Q(0), None)
        with self.assertRaises(ValueError):
            cuts.cost(t, tuple(-v for v in w), Q(0), Q(1))

    def test_no_false_exclusion(self):
        # The signal xy alone fits these three exact point gates at all 25 frequencies.
        for j in range(3, 28):
            u, v = Q(1, 4 * j), Q(1, j)
            t = [
                cuts.Row(Q(t), Q(0), y, s, "g")
                for t, y, s in ((-j, Q(0), -1), (0, Q(1), 1), (j, Q(0), -1))
            ]
            c = cuts.Cut.make(t, (-1, 2, -1), Q(0), Q(0), cuts.TAU_HI**2 * (u * u + v * v))
            self.assertFalse(c.covers((u, u, v, v), 32))

    def test_tamper(self):
        for kind in ("omit", "weight", "refine", "n", "jump"):
            s = load("calibration") | load("calibration_proof")
            c = s["certificate"]
            if kind == "omit":
                c["tree"].pop()
            elif kind == "weight":
                c["weights"][0][2] += 1
            elif kind == "refine":
                c["refine"] = 0
            elif kind == "n":
                c["sides"] = 2
            else:
                s["jump"] = 55
            with self.assertRaises(ValueError):
                mixing.study(s)


class Transfer(unittest.TestCase):
    def test_rotation_and_energy(self):
        w = Wave.load(load("a")["wave"])
        self.assertEqual(w.m * w.m + w.n * w.n, 1)
        e = w.energy(cuts.TAU_HI)
        for t in (0, 1, 29, 143, -1012):
            x = 2 * math.pi * t / float(w.slow)
            y = 2 * math.pi * t / float(w.fast)
            values = [
                (
                    float(a) * math.cos(h) + float(b) * math.sin(h),
                    2 * math.pi / float(period) * (float(b) * math.cos(h) - float(a) * math.sin(h)),
                )
                for (a, b), h, period in ((w.p, x, w.slow), (w.q, y, w.fast))
            ]
            lhs = sum(
                v * v + (2 * math.pi / float(p) * z) ** 2
                for (z, v), p in zip(values, (w.slow, w.fast), strict=True)
            )
            self.assertAlmostEqual(lhs, float(e), places=17)

    def test_wave(self):
        for k in ("a", "b", "north", "south"):
            w = Wave.load(load(k)["wave"])
            for day in range(-300, 3500, 73):
                t = w.reference + day
                r = w.point(t)
                x, y = [
                    float(a) * math.cos(2 * math.pi * day / float(u))
                    + float(b) * math.sin(2 * math.pi * day / float(u))
                    for (a, b), u in ((w.p, w.slow), (w.q, w.fast))
                ]
                v = (
                    float(w.offset + w.drift * day)
                    + float(w.m) / 2 * (x * x - y * y)
                    + float(w.n) * x * y
                )
                self.assertLessEqual(float(r.low) - 1e-10, v)
                self.assertGreaterEqual(float(r.high) + 1e-10, v)

    def test_full_and_partial(self):
        p = mixing.study(load("toy"))
        self.assertEqual(mixing.observe(p, load("good"))["status"], "all")
        self.assertEqual(mixing.observe(p, load("bad"))["status"], "refuted")
        z = {"data": {"series": {"sensor": {"window": [0, 2, 6, "1/4"]}}, "multiplier": 1}}
        self.assertEqual(mixing.observe(p, z)["status"], "some")
        with self.assertRaises(ValueError):
            mixing.observe(p, z | {"law": load("small")["law"]})

    def test_budget(self):
        a = load("a")
        self.assertEqual(mixing.study(a)["status"], "forecast")
        for key, value in (("period", 7599), ("fraction", "0.00999"), ("gain", 0)):
            other = deepcopy(a)
            other["law"][key] = value
            if key == "gain":
                with self.assertRaises(ValueError):
                    mixing.study(other)
            else:
                self.assertEqual(mixing.study(other)["status"], "refuted")

    def test_jump(self):
        z = load("jump")
        self.assertEqual(mixing.study(z)["status"], "forecast")
        z["jump"] = 53
        self.assertEqual(mixing.study(z)["status"], "refuted")
        z["jump"] = "free"
        self.assertEqual(mixing.study(z)["status"], "forecast")

    def test_two_energies(self):
        z = saved("peaks")["input"]
        self.assertEqual(mixing.study(z)["status"], "refuted")
        z["law"]["gain"] = 10
        self.assertEqual(mixing.study(z)["status"], "unresolved")
        z["spectrum"]["frequencies"] = [1, 3]
        with self.assertRaises(ValueError):
            mixing.study(z)

    def test_spectral_bound_for_all_mixing_angles(self):
        # Construct peak magnitudes from rational physical quadrature amplitudes.
        for j in range(-8, 9):
            s = Q(j, 8)
            m, n = 2 * s / (1 + s * s), (1 - s * s) / (1 + s * s)
            p, q = Q(3), Q(4)
            peaks = {
                "Xa": [str(m * p * p / 2), 0, 0],
                "Xb": [str(-m * q * q / 2), 0, 0],
                "Xc": [str(n * p * q), 0, 0],
            }
            e = cuts.TAU_HI**2 * (p * p + 4 * q * q)
            model = {
                "law": {"period": 1, "gain": str(e), "fraction": 1},
                "rate": 1,
                "scale": 1,
                "spectrum": {"frequencies": [1, 2], "readings": peaks},
            }
            r = mixing.study(model)
            self.assertEqual(r["status"], "unresolved")
            self.assertLessEqual(Q(r["demand_squared"]), e**2)
            if j:
                self.assertAlmostEqual(float(Q(r["demand_squared"]) / e**2), 1, places=13)
            for v in peaks.values():
                v[2] = "1/10"
            self.assertLessEqual(Q(mixing.study(model)["demand_squared"]), Q(r["demand_squared"]))

    def test_zeros(self):
        z = saved("peaks")["input"]
        z["law"]["gain"] = 10**5
        t = z["spectrum"]["readings"]
        t["Xa"] = [0, 0, 0]
        self.assertEqual(mixing.study(z)["status"], "refuted")
        t["Xb"] = [0, 0, 0]
        self.assertGreater(Q(mixing.study(z)["demand_squared"]), 0)
        t["Xc"] = [0, 0, 0]
        self.assertEqual(Q(mixing.study(z)["demand_squared"]), 0)


class Archive(unittest.TestCase):
    def test_workflow(self):
        flow = workflow.run(FLOW)
        results = flow["results"]
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/mixing.json").read_text())
        for k in KEYS:
            self.assertEqual(results[k], saved(k))
        self.assertEqual(figure(results), (OUT / "bounds.svg").read_text())
        self.assertEqual(validate(results), saved("controls"))
        self.assertEqual(saved("controls")["matrices"], 731264)

    def test_certificates(self):
        for k in PROOFS:
            doc = mixing_lean.certificate(saved(k))
            self.assertEqual(doc, (EX / f"{k}.lean").read_text())
            self.assertNotIn("sorry", doc)

    def test_report_forgery(self):
        bad = saved("a_more")
        bad["rows"]["Srnew"]["laserTwo"]["all"] = "100"
        with self.assertRaises(ValueError):
            mixing.audit(bad)
        bad = saved("period")
        bad["cover"]["matrices"] -= 1
        with self.assertRaises(ValueError):
            mixing.audit(bad)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "period.json")["ok"])
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            p = Path(tmp) / "model.json"
            q = Path(tmp) / "demo.lean"
            self.assertEqual(mixing.main([str(EX / "toy.toml"), "--json", str(p)]), 0)
            self.assertEqual(
                mixing.main(
                    ["--resume", str(p), "--read", str(EX / "good.toml"), "--emit", str(q)]
                ),
                0,
            )
            self.assertEqual(q.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(mixing.main(["--audit", str(p)]), 0)
            self.assertEqual(mixing.main(["--replay", str(p)]), 0)
