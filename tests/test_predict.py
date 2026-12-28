import io
import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

from physics_cas import (
    commands,
    mixing,
    predict,
    predict_fit,
    predict_lean,
    predict_search,
)
from physics_cas.predict_cover import (
    Cell,
    directions,
    leaves,
    receiver,
    setup,
    unpack,
    verify,
)
from physics_cas.predict_witness import windows
from research.mixing_inputs import load as old
from research.predict_audit import angles, check_cover, pi_bounds
from research.predict_checks import PAIRS, start_point
from research.predict_figure import figure
from research.predict_inputs import CONTROL, EX, OUT, ROOT, load, previous


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def spec(k):
    return load(k + "_base") | load(k + "_wave")


class Transport(unittest.TestCase):
    def test_order(self):
        m = load("compare")
        r = predict.generate(previous(), m)
        self.assertEqual(r["input"], load("order_base"))
        self.assertEqual(r["status"], "unresolved")
        x = deepcopy(previous())
        x["channels"]["E3_E2"]["profiles"]["mixPPP"] = "-3"
        t = predict.generate(x, m)["input"]["target"]
        self.assertEqual(t, {"first": ["585", "1/2"], "last": ["-40", "1/2"], "maximum": "0"})

    def test_change(self):
        s = mixing.study(load("source"))
        self.assertEqual(predict.generate(s, load("change"))["input"], load("size_base"))
        with self.assertRaises(ValueError):
            predict.generate(s, load("change") | {"extra": 3})

    def test_raw_epoch(self):
        d = old("small")
        for row in d["data"]["observations"]["series"]["lab"].values():
            row[0] += 3
            row[1] += 3
        x = load("change") | {"source": d}
        self.assertEqual(predict.study(x)["status"], "source_refuted")
        p, _, _ = setup(x)
        self.assertEqual(p.target[0].t, -43)
        (src, _), (rec, _) = windows(x)
        self.assertEqual((src[0].t, rec[0].t, len(src)), (3, -40, 6))

    def test_signed(self):
        q = {"rows": {"x": [10, 12, 7, 2, 1], "y": [12, 12, 6, 1]}, "response": -2, "gate": 2}
        a, b, *_ = receiver(q, 5)
        self.assertEqual((a.t, a.width, a.y, a.side, b.y, b.side), (6, 1, -6, 1, -1, -1))
        self.assertEqual([r.t for r in receiver(q | {"sampling": "all"}, 5)], [5, 5, 7, 7, 7, 7])
        self.assertEqual(receiver(q | {"sampling": "center"}, 5)[0].width, 0)
        with self.assertRaises(ValueError):
            receiver(q | {"response": 0}, 0)

    def test_enclosures(self):
        for k, n, m in [("short", 12, 22), ("fast", 36, 44), ("mid", 12, 22)]:
            p, _, _ = setup(load(k + "_base"))
            self.assertEqual((len(p.source), len(p.target)), (n, m))

    def test_witness(self):
        for k in ("short", "mid", "fast", "long", "drop", "first"):
            x = predict.observe(predict.study(load(k + "_base")), load(k + "_wave"))
            self.assertEqual(x, saved(k))
            self.assertEqual(x["status"], "counterexample")
            for label in ["source", "target"]:
                z = x[label]
                l, h = map(Q, z["inner"]["range"])
                a, b = map(Q, z["outer"]["range"])
                self.assertTrue(a <= l < Q(z["level"]) < h <= b)

    def test_wrong_period_energy(self):
        x = spec("fast")
        x["source"]["law"]["period"] = 9700
        self.assertEqual(predict.study(x)["status"], "unconfirmed")
        x = spec("fast")
        x["source"]["law"]["fraction"] = "1/200"
        self.assertEqual(predict.study(x)["status"], "unconfirmed")

    def test_failed_fit(self):
        x = spec("short")
        x["target"]["gate"] = 0
        z = predict.study(x)
        self.assertEqual(z["status"], "unconfirmed")
        self.assertNotIn("level", z["target"])
        x = spec("fast")
        x["witness"]["shape"]["drift"] = "5000"
        z = predict.study(x)
        self.assertEqual(z["target"], saved("fast")["target"])
        self.assertNotIn("level", z["source"])

    def test_closed_contract(self):
        d = spec("long")
        for v in (
            {"other": 1},
            {"sampling": "sometimes"},
            {"certificate": {}},
            {"witness": {}},
            {"witness": {"shape": d["witness"]["shape"] | {"offset": 1}}},
            {"target": d["target"] | {"sampling": "old"}},
        ):
            with self.assertRaises(ValueError):
                predict.study(d | v)
        with self.assertRaises(ValueError):
            predict.observe(saved("fast"), load("short_wave"))
        with self.assertRaises(ValueError):
            predict.observe(predict.study(load("fast_base")), {"target": {}})

    def test_change_witness(self):
        x = spec("long") | {"target": {"first": [1, 0], "last": [1, 0], "maximum": 1}}
        self.assertEqual(predict.study(x)["status"], "counterexample")
        x["target"]["maximum"] = -1
        self.assertEqual(predict.study(x)["status"], "unconfirmed")


class Exclusions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d = load("fixed_base")
        cls.p, _, _ = setup(cls.d)
        cls.proof = load("fixed_proof")["certificate"]
        cls.full = unpack(cls.proof, len(cls.p.source) + len(cls.p.target))

    def test_cover(self):
        r = predict.study(self.d | {"certificate": self.proof})
        self.assertEqual(r, saved("fixed"))
        self.assertEqual(r["status"], "incompatible")
        self.assertEqual(check_cover(r)["matrices"], 66040)
        self.assertGreater(r["cover"]["time_splits"], 0)

    def test_lost_balance(self):
        w = self.full["weights"][0]
        nz = [i for i, u in enumerate(w) if u]
        for i in (nz[0], nz[-1]):
            v = list(w)
            v[i] += 1
            with self.assertRaises(ValueError):
                self.p.make(v)
        q = list(w)
        q[0] += 1
        q[1] -= 1
        with self.assertRaises(ValueError):
            self.p.make(q)
        with self.assertRaises(ValueError):
            self.p.make([-v for v in w])

    def test_sparse_parser(self):
        for s in ("", "0:1 ", "1:2 0:3", "0:0", "00:1", "0:-2 0:3", "3:1", "-1:55", "1:+4"):
            with self.assertRaises(ValueError):
                unpack(self.proof | {"cuts": [s]}, 3)
        self.assertEqual(predict_search.compact(self.full), self.proof)
        self.assertEqual(
            tomllib.loads(predict_search.encode(self.full)), {"certificate": self.proof}
        )

    def test_bound_missing(self):
        for key, v in (("tree", [0]), ("refine", 7), ("sides", 0), ("cuts", ["1:4"])):
            with self.assertRaises(ValueError):
                verify(self.p, self.proof | {key: v})

    def test_tree(self):
        for tree in ([-2, 0], [1], [False], [0, 0], [-1000, 0, 0], [-3] * 12 + [0] * 13):
            with self.assertRaises(ValueError):
                list(leaves(self.p, 4, tree, 1))
        with self.assertRaises(ValueError):
            list(leaves(self.p, 4, [0], 2))

    def test_angles(self):
        pi_bounds()
        for n in (2, 3, 4, 17, 512):
            for (x, y, z), (a, b, c) in zip(angles(n), directions(n), strict=True):
                self.assertEqual((x * c, y * c), (a * z, b * z))
        cell = Cell(self.p, self.p.box, (0, 5))
        l, r = cell.divide(-3)
        self.assertEqual((l.arc, r.arc), ((0, 2), (2, 5)))
        left, right = [a.problem.source[0] for a in cell.divide(-4)]
        self.assertEqual(left.t + left.width, right.t - right.width)
        self.assertEqual(left.width * 2, self.p.source[0].width)

    def test_proposal(self):
        p = self.p
        w = self.full["weights"][0]
        a, _, b, _ = p.box
        with patch.object(predict_search, "propose_weights", return_value=[t / 10**8 for t in w]):
            self.assertEqual(predict_search.propose(p, a, b), p.balanced(w))
        with patch.object(predict_search, "propose_weights", return_value=None):
            with self.assertRaises(predict_search.Uncovered) as ex:
                predict_search.find(self.d, budget=1)
            self.assertEqual(ex.exception.hint["attempts"], 1)
        with self.assertRaises(ValueError):
            predict_search.find(self.d, timing=[100])

    def test_forged(self):
        x = saved("fast")
        x["energy"][1] = "0"
        with self.assertRaises(ValueError):
            predict.audit(x)
        with self.assertRaises(ValueError):
            predict_lean.certificate(x)

    def test_independent_levels(self):
        x = spec("mid")
        for row in x["target"]["rows"].values():
            row[2] = str(Q(row[2]) + 9)
        for row in x["source"]["data"]["contrasts"]:
            row[2] = str(Q(row[2]) - 17)
        r = predict.study(x)
        s = saved("mid")
        self.assertEqual(r["status"], "counterexample")
        self.assertEqual(Q(r["source"]["level"]), Q(s["source"]["level"]) - 17)
        self.assertEqual(
            Q(r["target"]["level"]), Q(s["target"]["level"]) + 9 / Q(x["target"]["response"])
        )

    def test_larger_error_does_not_inherit_exclusion(self):
        x = deepcopy(self.d)
        x["target"]["gate"] = 10
        with self.assertRaises(ValueError):
            predict.study(x | {"certificate": self.proof})

    def test_examples(self):
        checks = saved("controls")
        self.assertEqual(checks["control"], CONTROL)
        self.assertEqual(checks["proposal"], start_point())
        for a, b in PAIRS.items():
            self.assertLess(Q(checks["examples"][b]["ratio"]["required"][1]), Q(CONTROL))
            self.assertGreater(
                Q(checks["periods"][a]["witness_at"]), checks["periods"][a]["excluded_through"]
            )
        self.assertEqual(figure(checks), (OUT / "curve.svg").read_text())
        self.assertEqual(tomllib.loads(predict_fit.encode(load("fast_wave"))), load("fast_wave"))
        self.assertEqual(
            len(json.loads((ROOT / "reports/workflow/predict.json").read_text())["results"]), 33
        )

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "fast.json")["ok"])
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            p = Path(tmp) / "base.json"
            q = Path(tmp) / "fast.lean"
            self.assertEqual(predict.main([str(EX / "fast_base.toml"), "--json", str(p)]), 0)
            self.assertEqual(
                predict.main(
                    ["--resume", str(p), "--read", str(EX / "fast_wave.toml"), "--emit", str(q)]
                ),
                0,
            )
            self.assertEqual(q.read_text(), (EX / "fast.lean").read_text())
            self.assertEqual(predict.main(["--audit", str(p)]), 0)
            self.assertEqual(predict.main(["--replay", str(p)]), 0)
