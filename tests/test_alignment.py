import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from physics_cas import alignment as api
from physics_cas import alignment_geometry as geo
from physics_cas import alignment_lean, commands, lab, workflow
from physics_cas.alignment_spectrum import NAMES, Disk, frequencies
from physics_cas.spectral_relations import search
from research.alignment_checks import PROOFS, count, validate
from research.alignment_figure import figure
from research.alignment_inputs import (
    DESIGN,
    FLOW,
    PAIR,
    ROOT,
    archived,
    inputs,
    spectrum,
)
from research.reciprocity_inputs import geometry

EX = ROOT / "examples/alignment"
REPORT = ROOT / "reports/alignment"


def saved(k):
    return json.loads((REPORT / f"{k}.json").read_text())


class Discovery(unittest.TestCase):
    def test_discovery(self):
        h = search(api.hypothesis())
        self.assertEqual([t["rank"] for t in h], [7, 28, 83, 203])
        self.assertEqual([len(t["new"]) for t in h], [0, 0, 1, 0])
        self.assertEqual(h[3]["inherited"], 7)
        self.assertEqual(
            h[2]["new"],
            [[[2, ["Xa", "Xb", "Yc"]], [-1, ["Xa", "Xc", "Yb"]], [-1, ["Xb", "Xc", "Ya"]]]],
        )
        for t in search(api.hypothesis(True)):
            self.assertEqual(t["rank"], t["monomials"])
            self.assertFalse(t["new"])

    def test_inhomogeneous(self):
        laws = search(inputs()["simple"])
        self.assertEqual(
            laws[1]["new"], [[[1, ["gap", "gap"]], [1, ["ratio"]], [-1, ["width", "width"]]]]
        )

    def test_overlapping_consequences(self):
        data = {
            "latent": ["x"],
            "outputs": {"u": "2*x+1", "v": "4*x+2", "w": "x", "s": "x^2"},
            "degree": 3,
        }
        r = search(data)
        self.assertEqual([t["rank"] for t in r], [3, 5, 7])
        self.assertEqual([len(t["new"]) for t in r], [2, 1, 0])

    def test_zero_and_constant(self):
        r = search({"latent": ["x"], "outputs": {"a": "0", "b": "1/2"}, "degree": 2})
        self.assertEqual(r[1]["inherited"], 5)
        self.assertEqual(r[0]["rank"], 1)

    def test_reject(self):
        z = inputs()["simple"]
        for item in (
            {"degree": True},
            {"degree": 7},
            {"latent": ["width", "b"]},
            {"extra": "ok"},
            {"outputs": {"a1": "a*b", "b1": "b^9"}},
            {"outputs": {"f": "a^2/b", "g": "b"}},
            {"outputs": {"f": "a/a", "g": "b"}},
            {"outputs": {"f": "sin(a)", "g": "b"}},
        ):
            with self.subTest(item=item), self.assertRaises(ValueError):
                api.study(z | item)

    def test_no_fake_certificate(self):
        r = api.study({"latent": ["x", "y"], "outputs": {"a": "x", "b": "y"}, "degree": 3})
        with self.assertRaises(ValueError):
            alignment_lean.certificate(r)


class Reconstruction(unittest.TestCase):
    def test_generated(self):
        rng = Random(812)

        def integer():
            return Q(rng.randint(-5, 5))

        checks = 0
        for ratio, h, k, t in product((3, 4), (-1, 0, 1), (0, 2, -3), (0, 6, -4)):
            if not h and not k:
                continue
            for case in range(9):
                p = (integer(), integer()) if case != 1 else (Q(0), Q(0))
                q = (integer(), integer()) if case != 2 else (Q(0), Q(0))
                g = integer()
                xy = spectrum(
                    ((h, -h, k), (t + h * g, t - h * g, g * k)), ratio, p, q, rotation=(Q(1), Q(0))
                )
                r = api.study({"frequencies": [1, ratio], "readings": xy})
                self.assertEqual(r["status"], "possible", (h, k, t, g, p, q))
                self.assertIn("realization", r["observation"])
                checks += 1
        self.assertEqual(checks, 432)

    def test_irrational_overlap(self):
        # The fast double is 1+i. The two allowed signs of the difference
        # line are ±(1-i)/sqrt(2) despite the rational total.
        d = {
            k + label: z
            for k in "XY"
            for label, z in zip("abc", [[1, -1, 0], [1, 1, 0], [0, 1, 0]], strict=True)
        }
        z = api.study({"frequencies": [1, 3], "readings": d})
        self.assertEqual(z["status"], "possible")
        self.assertEqual(z["observation"]["realization"]["overlap"], ["sqrt(2)/2", "-sqrt(2)/2"])

    def test_phases(self):
        for key, line in (("phase", "slow"), ("sign", "orientation")):
            r = api.study(inputs()[key])
            self.assertEqual(r["status"], "refuted")
            self.assertEqual(r["observation"]["residual"], ["0", "0", "0"])
            self.assertIn(line, r["observation"]["phase_failure"])

    def test_singular(self):
        case = inputs()["blind"]
        case["readings"]["Xb"] = [0, 0, 1]
        z = api.study(case)
        self.assertEqual(z["observation"]["reason"], "singular_prediction")
        self.assertNotIn("prediction", z["observation"])

    def test_every_target(self):
        data = inputs()
        sample = data["blind"]["readings"] | data["hit"]["readings"]
        for target in NAMES:
            m = sample.copy()
            z = m.pop(target)
            s = api.study(DESIGN | {"readings": m})
            forecast = s["observation"]["prediction"][target]
            self.assertEqual(list(map(Q, z)), list(map(Q, forecast)))
            check = api.observe(s, {"readings": {target: z}})
            self.assertEqual(check["status"], "possible")
            self.assertIn("AlignmentLaw.forecast", alignment_lean.certificate(s))

    def test_underdetermined(self):
        data = {name: [0, 0, 0] for name in NAMES}
        for name in NAMES:
            s = api.study(DESIGN | {"readings": data | {name: [1, 0, 0]}})
            self.assertEqual(s["status"], "refuted" if name == "Yc" else "possible")
        for m in (
            {"Ya": [1, 0, 0], "Yb": [1, 0, 0]},
            {"Xa": [1, 0, 0], "Yb": [1, 0, 0]},
            {"Xa": [1, 0, 0], "Xc": [1, 0, 0]},
            {"Xc": [1, 0, 0], "Ya": [1, 0, 0]},
        ):
            r = api.study(DESIGN | {"readings": data | m})
            self.assertEqual(r["status"], "refuted")

    def test_resonant_hidden(self):
        base = {"frequencies": [1, 3]}
        data = {name: [0, 0, 0] for name in NAMES} | {"Xc": [0, 2, 0], "Xa": [2, 0, 0]}
        z = api.study(base | {"readings": data})
        self.assertEqual(z["status"], "possible")
        self.assertEqual(z["observation"]["realization"]["mixing_squared"], "0")
        self.assertEqual(z["observation"]["realization"]["overlap"], ["2", "0"])
        data["Xa"] = [3, 0, 0]
        self.assertEqual(api.study(base | {"readings": data})["status"], "refuted")

    def test_resolution(self):
        self.assertTrue(frequencies([1, 3], 2)["resolved"])
        self.assertTrue(frequencies([1, 3], 2)["overlap"])
        self.assertFalse(frequencies([1, "3.01"], "0.02")["resolved"])
        self.assertTrue(frequencies([1, "3.01"], "0.01")["resolved"])
        for xy in ([0, 1], [1, 0], [1, 1], [1, 3, 4], [1, False]):
            with self.assertRaises(ValueError):
                frequencies(xy, 1)


class ErrorBounds(unittest.TestCase):
    def test_conservative(self):
        rng = Random(78)

        def draw():
            return Disk(
                Q(rng.randint(-10, 10), 7), Q(rng.randint(-20, 20), 11), Q(rng.randint(0, 5), 6)
            )

        def inside(z):
            return Disk(z.re + 3 * z.radius / 5, z.im - 4 * z.radius / 5)

        for _ in range(80):
            a, b = draw(), draw()
            self.assertTrue(a.length(False) ** 2 <= a.squared <= a.length(True) ** 2)
            for z, x in (
                (a * b, inside(a) * inside(b)),
                (a + b, inside(a) + inside(b)),
                (a - b, inside(a) - inside(b)),
                (a.conjugate(), inside(a).conjugate()),
            ):
                self.assertLessEqual((x - z).squared, z.radius**2)

    def test_reject_bad_inputs(self):
        for spec in (
            {"resolution": -1},
            {"degree": 2},
            {"pair": PAIR},
            {"slots": 1},
            {"readings": {"Xa": [1, 2, -1]}},
            {"readings": {"bad": [1, 2, 3]}},
            {"readings": {"Xa": [1, 2]}},
            {"readings": {"Xa": [1, 2, 0.1]}},
        ):
            with self.assertRaises(ValueError):
                api.study(DESIGN | spec)

    def test_nearby(self):
        data = inputs()
        initial = api.study(data["noise"])
        r = initial["observation"]["prediction"]["Yc"]
        self.assertEqual(r[:2], ["48", "16"])
        self.assertTrue(Q("2.6136") < Q(r[2]) < Q("2.6137"))
        self.assertEqual(api.observe(initial, data["reject"])["status"], "refuted")
        self.assertEqual(api.study(data["loose"])["status"], "unresolved")

    def test_ambiguous_degenerate(self):
        data = {k: [0, 0, 1] for k in NAMES} | {"Yc": [1, 1, 1]}
        self.assertEqual(api.study(DESIGN | {"readings": data})["status"], "unresolved")


class Geometry(unittest.TestCase):
    def test_gap(self):
        rng = Random(78)
        for _ in range(220):
            lo, hi = sorted(Q(rng.randrange(-100, 101), rng.randint(1, 40)) for _ in range(2))
            d = geo.first(lo, hi)
            i, j = d["correlations"]
            n = d["count"]
            self.assertTrue(lo <= -Q(i, j) <= hi)
            self.assertEqual(max(abs(i), abs(j)), n)
            for b in range(1, n):
                self.assertFalse(any(lo <= Q(a, b) <= hi for a in range(1 - n, n)))
            if d.get("neighbours"):
                a, b, c, f = d["neighbours"]
                self.assertEqual(b * c - a * f, 1)
                self.assertEqual(n, b + f)

    def test_point(self):
        for ratio in (Q(0), Q(-1), Q(3), Q(1023, 1024), Q(-8, 5), Q(1, 10**72), Q(9, 10)):
            item = geo.first(ratio, ratio)
            self.assertEqual(item["count"], max(abs(ratio.numerator), ratio.denominator))

    def test_axes(self):
        for edges in ([(0, 1), (1, 2)], [(0, 1), (0, 2)], [(2, 0), (2, 1)]):
            for i, j in product(range(-7, 8), repeat=2):
                axes = geo.construction(edges, [i, j])
                self.assertEqual(sum(n for n, _ in axes), max(abs(i), abs(j)))
                self.assertTrue(all(abs(u) <= 1 for _, z in axes for u in z))

    def test_slots(self):
        for n in range(7):
            self.assertEqual(count(n, [(0, 1), (1, 2)]), geo.balanced(n))

    def test_rank_two(self):
        t = geo.catalogue(geometry(), PAIR, 4)
        self.assertEqual(t["assignments"], 16777216)
        self.assertEqual(t["profiles"]["mixPPP"]["balanced"], t["assignments"])
        for name, pair in (("mixPPN", [7, 7]), ("mixPNP", [1490, 4832]), ("mixPNN", [4843, 15703])):
            p = t["profiles"][name]
            self.assertEqual(p["balanced"], 3469888)
            self.assertEqual([p["sources"][k]["first"]["count"] for k in ("Earth", "Sun")], pair)
            if name == "mixPPN":
                self.assertIsNone(p["joint"])
            else:
                self.assertTrue(p["joint"]["sharp"])
                self.assertGreater(Q(p["joint"]["lower"]), Q("1.30742e-6"))

    def test_unresolved(self):
        self.assertIsNone(geo.bounds([(Q(-1), Q(0)), (Q(2), Q(1))]))
        self.assertIsNone(geo.separate({}))
        self.assertEqual(geo.source(([(Q(0), Q(1))], []), [(0, 1), (1, 2)])["status"], "unresolved")

    def test_invalid(self):
        g = geometry()
        for props in (
            {"source": ["Earth", "Earth"]},
            {"variation": "missing"},
            {"sectors": ["hyper", "weak"]},
            {"sectors": False},
            {"source": 1},
        ):
            with self.assertRaises(ValueError):
                geo.catalogue(g | props, PAIR, 1)
        for n in (True, 129, -1):
            with self.assertRaises(ValueError):
                geo.catalogue(g, PAIR, n)

    def test_nonzero_response(self):
        g = geometry()
        g["slopes"]["alpha"] = "0"
        with self.assertRaises(ValueError):
            geo.catalogue(g, PAIR, 1)


class Roundtrip(unittest.TestCase):
    def test_workflow(self):
        self.assertEqual(archived(), inputs())
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/alignment.json").read_text())
        rows = flow["results"]
        self.assertEqual(validate(rows), saved("controls"))
        for k in inputs():
            self.assertEqual(rows[k], saved(k))
        self.assertEqual(figure(rows), (REPORT / "sources.svg").read_text())

    def test_certificates(self):
        for name in PROOFS:
            r = saved(name)
            self.assertEqual(alignment_lean.certificate(r), (EX / f"{name}.lean").read_text())
        for k, word in (
            ("sign", "wrongSign"),
            ("phase", "nonreal"),
            ("noise", "forecast"),
            ("fault", "away"),
            ("geometry", "two"),
        ):
            self.assertIn("AlignmentLaw." + word + " ", (EX / f"{k}.lean").read_text())

    def test_tamper(self):
        base = saved("geometry")
        for key in ("input", "library", "catalogue", "format", "status", "layout", "observation"):
            changed = deepcopy(base)
            if key == "input":
                changed[key]["frequencies"] = [1, 3]
            else:
                changed[key] = "wrong"
            with self.assertRaises(ValueError):
                api.audit(changed)

    def test_handoff(self):
        parent = json.loads((ROOT / "reports/hierarchy/standard.json").read_text())
        z = api.generate(parent, inputs()["geometry"])
        self.assertEqual(z, saved("geometry"))
        self.assertEqual(z["observation"]["missing"], list(NAMES))
        with self.assertRaises(ValueError):
            api.generate(parent, {"geometry": {}})
        with self.assertRaises(ValueError):
            api.observe(z, {"readings": {}})
        with self.assertRaises(ValueError):
            api.observe(saved("noise"), {"readings": {"Xa": [0, 0, 0]}})
        with self.assertRaises(ValueError):
            api.observe(saved("simple"), inputs()["hit"])

    def test_cli(self):
        self.assertIs(commands.engine("alignment"), api)
        self.assertTrue(commands.replay_one(REPORT / "direct.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            path = Path(d) / "noise.json"
            target = Path(d) / "reject.lean"
            self.assertEqual(api.main([str(EX / "noise.toml"), "--json", str(path)]), 0)
            self.assertEqual(
                api.main(
                    [
                        "--resume",
                        str(path),
                        "--read",
                        str(EX / "reject.toml"),
                        "--emit",
                        str(target),
                    ]
                ),
                0,
            )
            self.assertEqual(target.read_text(), (EX / "reject.lean").read_text())
            self.assertEqual(api.main(["--audit", str(path)]), 0)
            self.assertEqual(api.main(["--replay", str(path)]), 0)
