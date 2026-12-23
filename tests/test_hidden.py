import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import causality, commands, hidden, hidden_lean, workflow
from physics_cas.causality_symbol import negative
from physics_cas.hidden_bound import certificate
from physics_cas.hidden_cone import build, classify, parameter, scale, signs
from physics_cas.hidden_probes import components, infer
from physics_cas.hidden_space import discover, invariants, unitary
from research.hidden_checks import LEAN, ROOT, matrix, read

REPORTS = ROOT / "reports/hidden"


def saved(k):
    return json.loads((REPORTS / f"{k}.json").read_text())


class Discovery(unittest.TestCase):
    def test_counts(self):
        for m, d, n in ((1, 6, 0), (2, 6, 0), (2, 8, 3), (3, 4, 0), (3, 6, 3)):
            r = hidden.study({"fields": m, "degree": d})
            self.assertEqual(r["space"]["hidden"], n)
            self.assertEqual(len(r["fit"]["plan"]), n)

    def test_gram_and_volume(self):
        values = list(range(-7, 11))
        F = matrix(values)
        G = F.T * F
        p = invariants(3, values)
        self.assertEqual(F.det(), p[-2] + sp.I * p[-1])
        for k, (i, j) in enumerate(((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))):
            self.assertEqual(sp.expand(G[i, j]), p[k] + sp.I * p[k + 6])
        self.assertEqual(sp.expand(G.det() - F.det() ** 2), 0)

    def test_identity(self):
        det = saved("three")["space"]["basis"][0]
        data = hidden.study({"fields": 3, "terms": [det, "p^2-q^2", "p^2+q^2"]})
        self.assertEqual(data["space"]["hidden"], 2)
        self.assertEqual(data["space"]["identities"], 1)
        self.assertEqual(len(data["fit"]["plan"]), 2)

    def test_hidden_cancellation(self):
        spec = {"fields": 3, "terms": ["x11^3+p^2", "x11^3+q^2", "y22^3"]}
        space = discover(spec)
        self.assertEqual(len(space.modes), 1)
        self.assertEqual(space.report["visible_rank"], 2)
        _, _, _, basis = infer(space, spec)
        self.assertEqual(basis, [(1,)])

    def test_directional_coefficients(self):
        space = discover(read("two"))
        h = sp.Symbol("h", real=True)
        point = tuple(map(sp.Integer, range(-5, 7)))
        F = sp.diag(1, h, h) * matrix([*point[:6], 0, 0, 0, *point[6:], 0, 0, 0])[:, :2]
        det = (F.T * F).det()
        cols = [sp.im(det) ** 2, sp.re(det) * sp.im(det), sp.re(det) ** 2]
        for degree in (4, 6, 8):
            self.assertEqual(
                space.row(point, degree), tuple(sp.expand(col).coeff(h, degree) for col in cols)
            )
            self.assertEqual(space.row(point, degree, 6), (0, 0, 0))

    def test_no_measurement(self):
        data = hidden.study(read("lower") | {"readings": [{"point": {}, "order": 4, "value": "1"}]})
        self.assertEqual(data["fit"]["status"], "conflict")
        self.assertEqual(data["fit"]["weights"], {"0": "1"})

    def test_planner(self):
        start = saved("three")
        p = hidden.observe(start, {"values": ["1"]})
        self.assertEqual(len(p["fit"]["plan"]), 2)
        self.assertEqual(len(p["input"]["readings"]), 1)
        self.assertEqual(p["input"]["readings"][0]["degree"], 6)
        self.assertNotIn("readings", start["input"])
        with self.assertRaises(ValueError):
            hidden.observe(start, {"values": ["0"] * 4})

    def test_unitary(self):
        self.assertEqual(unitary(1)[1]["weights"], ["1"])
        self.assertEqual(unitary(2)[1]["weights"], ["1", "2", "1"])
        self.assertEqual(unitary(3)[1]["weights"], ["1", "2", "2", "1", "2", "1"])

    def test_bad_basis(self):
        for bad in (
            {"fields": True, "degree": 6},
            {"fields": 4, "degree": 4},
            {"fields": 3, "degree": 5},
            {"fields": 3, "terms": ["p"]},
            {"fields": 3, "terms": ["p^2/x11"]},
            {"fields": 3, "terms": ["q^2*x11^3"]},
            {"fields": 2, "terms": ["p*q"]},
            {"fields": 2, "terms": ["cos(x11)"]},
            {"fields": 3, "terms": ["0"]},
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                hidden.study(bad)


class Rays(unittest.TestCase):
    def test_failing_forms(self):
        for name, degree in (("pair", 18), ("volume", 16)):
            data = hidden.replay(REPORTS / f"{name}.json")
            self.assertEqual(data["weak"]["status"], "outside")
            self.assertEqual(data["weak"]["power"], degree)
            self.assertNotIn("uniform", data)

    def test_vanishing_leading_terms(self):
        c = (parameter**2 - 2) ** 2
        M = sp.diag(c * scale**2 + 3 * c * scale**6 - scale**10, 0)
        rows = signs(M)
        self.assertEqual([p for p, _ in rows[0][1]], [2, 10])
        for val in (sp.sqrt(2), -sp.sqrt(2), sp.S.One):
            r = classify(rows, lambda a, val=val: int(sp.sign(a.subs(parameter, val))))
            self.assertEqual(r["status"], "passes" if val == 1 else "outside")

    def test_threshold(self):
        r = saved("repair")
        t = r["weak"]
        self.assertEqual(r["example"]["weights"], ["1", "2"])
        self.assertEqual(r["input"]["readings"], saved("volume")["input"]["readings"])
        for row in t["points"] + t["bands"]:
            v = sp.Rational(row["at"][0] if "at" in row else row["sample"])
            self.assertEqual(row["status"], "passes" if v > 1 else "outside")
            if v == 1:
                self.assertEqual(row["power"], 44)
        sub = hidden.observe(r, {"interval": ["-1", "1"]})
        self.assertEqual(sub["weak"]["status"], "excluded")
        self.assertNotIn("example", sub)

    def test_redundant_reading(self):
        r = saved("repair")
        data = hidden.observe(r, {"readings": r["input"]["readings"][:1]})
        self.assertEqual(r["weak"], data["weak"])

    def test_reveal(self):
        r = hidden.observe(saved("repair"), read("tenth"))
        self.assertEqual(r["example"], saved("repair")["example"])
        self.assertEqual(r["fit"]["status"], "identified")
        self.assertNotIn("interval", r["input"])

    def test_nonpositive(self):
        space = discover({"fields": 3, "terms": ["p^2+q^2", "p*q"]})
        self.assertIsNone(certificate(space, (1, 0)))
        self.assertIsNone(certificate(space, (1, 3)))

    def test_rank_one(self):
        seed = hidden.study({"fields": 3, "terms": ["p^2"], "fixed": {"0": "1"}})
        r = hidden.dress(seed, read("repair"))
        self.assertEqual(r["weak"]["status"], "feasible")
        model = {"fields": 3, "terms": ["p^2*(1+2*(" + unitary(3)[0] + "))"], "fixed": {"0": "1"}}
        self.assertEqual(hidden.study(model)["uniform"]["lambda"], "1")

    def test_unequal_gram_bounds(self):
        space = discover({"fields": 3, "terms": ["(p^2+q^2)*(1+2*(" + unitary(3)[0] + ")+x11^2)"]})
        data = certificate(space, (1,))
        self.assertEqual((data["lower"], data["upper"]), ("2", "3"))

    def test_bad_rays(self):
        spec = {"fields": 3, "terms": ["p^2"], "interval": ["0", "1"]}
        for raw in (
            {"point": {"a1": "1"}, "normal": ["1", "1", "0"]},
            {"point": {}, "normal": ["1", "0", "0"]},
            {"point": {"y": "1"}, "normal": ["1", "0", "0"]},
        ):
            with self.assertRaises(ValueError):
                hidden.study(spec | {"rays": {"first": raw}})
        with self.assertRaises(ValueError):
            hidden.dress(saved("volume"), {"multiply": ["1"]})


class Integration(unittest.TestCase):
    def test_complete_cone(self):
        a, b = (causality.replay(REPORTS / f"{k}.json") for k in ("broken", "fixed"))
        self.assertEqual(a["cone"]["status"], "outside")
        self.assertEqual(b["cone"]["status"], "inside")
        self.assertEqual(b["cone"]["source"], "volume")
        self.assertEqual(b["uniform"]["margins"]["cone"], "2105/4096")
        for x, sign in ((a, 1), (b, -1)):
            lo, hi, _ = x["modes"]["beam"]["real"][-1]
            self.assertGreater(sign * (sp.Rational(lo if sign == 1 else hi) - 1), 0)

    def test_aligned(self):
        _, space, _, sample = hidden.run(saved("repair")["input"])
        state = {"a1": "1", "b1": "1/2", "c23": "3"}
        self.assertEqual(build(space, sample, state).hessian, sp.diag(*([1] * 9 + [-1] * 9)))

    def test_weak_fields(self):
        _, space, _, sample = hidden.run(saved("repair")["input"])
        for j in range(3):
            point = {
                name: str(sp.Rational(((i + 5) * (j + 3)) % 11 - 5, 80))
                for i, name in enumerate(space.order)
            }
            self.assertLess(sum(c**2 for c in components(space, point)), sp.Rational(1, 8))
            sys = build(space, sample, point)
            self.assertTrue(sys.positive)
            for n in ((1, 0, 0), (0, 0, 1), (sp.Rational(3, 5), 0, sp.Rational(-4, 5))):
                self.assertIsNone(negative(sys.temporal(n, 1)))

    def test_forbid_extrapolation(self):
        spec = read("finite") | {"point": {"a1": "1", "b2": "1", "c3": "1"}}
        _, info = causality.build(spec | {"hidden": saved("repair")["input"]})
        self.assertNotIn("uniform", info)

    def test_workflow(self):
        path = ROOT / "examples/workflow/hidden.toml"
        first = workflow.run(path, through="three")
        self.assertEqual(
            workflow.run(path, prior=first),
            json.loads((ROOT / "reports/workflow/hidden.json").read_text()),
        )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            out = Path(tmp) / "r.json"
            self.assertEqual(
                hidden.main(
                    [
                        "--resume",
                        str(REPORTS / "three.json"),
                        "--read",
                        str(ROOT / "examples/hidden/volume.toml"),
                        "--json",
                        str(out),
                    ]
                ),
                0,
            )
            self.assertTrue(commands.replay_one(out)["ok"])
            data = json.loads(out.read_text())
            self.assertEqual(data, saved("volume"))
            data["weak"]["status"] = "passes"
            with self.assertRaises(ValueError):
                hidden.audit(data)

    def test_lean(self):
        for key in LEAN:
            self.assertEqual(
                hidden_lean.certificate(saved(key)),
                (ROOT / f"examples/hidden/{key}.lean").read_text(),
            )
