"""Cross-check inverse intensity maps, invisible interactions and experimental design."""

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import (
    amplitude,
    amplitude_lean,
    commands,
    intensity,
    intensity_lean,
    resilient,
    workflow,
)
from physics_cas.intensity_laws import columns, dump, total
from physics_cas.intensity_series import factor, grid, sample
from research.intensity_checks import LEAN, ROOT, designs, family, grid_check

EX = ROOT / "examples/intensity"
DATA = ROOT / "reports/intensity"
FLOW = ROOT / "examples/workflow/intensity.toml"


def saved(key):
    return json.loads((DATA / (key + ".json")).read_text())


def spec(h, d, *masses):
    return {"spin": h, "degree": d, "masses2": list(map(str, masses))}


def generate(h, d, masses, coeff, mode="spectra"):
    return spec(h, d, *masses) | {
        mode: [
            dump(total(h, Q(m), coeff).as_dict())
            if mode == "spectra"
            else sample(h, d, Q(m), coeff)
            for m in masses
        ]
    }


class Ambiguities(unittest.TestCase):
    def test_ranks_interpolation(self):
        self.assertEqual(family(), saved("controls")["family"])

    def test_sharp_low_order_threshold(self):
        for h in range(2, 5):
            for n in range(1, h):
                masses = range(1, n + 1)
                a = intensity.study(spec(h, h + n - 1, *masses))
                b = intensity.study(spec(h, h + n, *masses))
                self.assertEqual(a["status"], "injective")
                self.assertEqual(b["first_weight"], h + n)
                self.assertTrue(all(i < h for i, *_ in b["difference_half"]))

    def test_rational_masses(self):
        r = intensity.study(spec(2, 11, "5/3", "2/7"))
        self.assertEqual(r["first_weight"], 11)
        self.assertNotEqual(*r["next"]["intensities"])
        self.assertEqual(intensity.observe(r, {"masses2": ["1"]})["status"], "injective")

    def test_center_restriction(self):
        r = intensity.study(spec(2, 11, 1, 2) | {"center": [[0, 0, 0, "1"]]})
        self.assertEqual(r["status"], "no_pair_at_center")
        self.assertNotIn("branches", r)

    def test_nonzero_center(self):
        r = intensity.study(spec(2, 4, 1) | {"center": [[0, -1, 0, "-1/4"], [0, 0, 0, "1"]]})
        self.assertEqual(r["first_weight"], 3)
        self.assertIn([0, -1, 0, "-1/4"], r["branches"]["left"])

    def test_distinct_proof_and_algorithm_limits(self):
        r = intensity.study(spec(2, 10, 1, 2))
        self.assertEqual(r["required_masses"], {"unique": 2, "series": 3})
        self.assertEqual(r["status"], "injective")
        self.assertNotIn("plan", r)

    def test_domain(self):
        for raw in [
            spec(0, 3, 1),
            spec(True, 2, 1),
            spec(2, 11, 0, 1),
            spec(2, 11, -1),
            spec(2, 11, 1, "2/2"),
            spec(2, 24, 1),
            spec(2, 11),
            {},
            spec(1, 3, 1) | {"extra": 1},
        ]:
            with self.assertRaises(ValueError):
                intensity.study(raw)

    def test_invalid_contact(self):
        for c in [
            [[1, -1, 0, "1"]],
            [[1, 0, 0, "1"]] * 2,
            [[0, 0, 1, "2"]],
            [[True, 0, 0, "1"]],
            [[0, 0, 0, 0.5]],
        ]:
            with self.assertRaises(ValueError):
                intensity.study(spec(2, 3, 1) | {"center": c})


class Recovery(unittest.TestCase):
    def test_dense_layers_and_pole(self):
        for h, d, masses in (
            (1, 5, [2, 3]),
            (2, 6, [1, 2, 3, 5]),
            (3, 9, [2, 4, 5, 9]),
            (4, 5, [1, 2]),
        ):
            coeff = {key: Q((-1) ** n, n + 1) for n, (_, key) in enumerate(columns(h, d))}
            self.assertEqual(intensity.study(generate(h, d, masses, coeff))["law"], dump(coeff))

    def test_minimal(self):
        self.assertEqual(intensity.study(generate(2, 2, [1], {}, "grid"))["law"], [])

    def test_blind_pair_separated(self):
        r = saved("two")
        left, right = (
            intensity.observe(r, {"mode": "spectra", "masses2": ["1", "2", "3"], "branch": side})
            for side in ("left", "right")
        )
        self.assertEqual(left["input"]["spectra"][:2], right["input"]["spectra"][:2])
        self.assertNotEqual(left["law"], right["law"])
        self.assertEqual(left["law"], saved("left")["law"])
        self.assertNotIn("branch", left["input"])

    def test_physical_grid(self):
        for t, ss in grid(3, 12, Q(4, 5)):
            for s in ss:
                self.assertTrue(-2 * s**2 / (Q(4, 5) + 2 * s) < t < 0)
        self.assertEqual(
            grid_check({k: saved(k) for k in ("two", "left", "right")}), saved("controls")["grid"]
        )

    def test_resume_external_grid(self):
        plan = saved("three")
        self.assertEqual(plan["plan"]["readings"], 588)
        self.assertEqual(
            intensity.observe(plan, {"grid": saved("left")["input"]["grid"]}), saved("left")
        )

    def test_inconsistent_held_out_mass(self):
        r = generate(2, 4, [1, 2, 3, 4], {(2, 0, 0): Q(2, 3)})
        r["spectra"][-1][-1][-1] = "789"
        result = intensity.study(r)
        self.assertEqual(result["residual"]["mass2"], "4")
        self.assertNotIn("law", result)

    def test_tampered_grid(self):
        raw = generate(2, 3, [1, 2], {(0, -1, 0): Q(1)}, "grid")
        raw["grid"][0][-1][0] = "12345"
        self.assertEqual(intensity.study(raw)["status"], "conflict")
        raw["grid"][0].pop()
        with self.assertRaises(ValueError):
            intensity.study(raw)

    def test_invalid_series(self):
        for r in [
            spec(2, 7, 1, 2) | {"spectra": [[], []]},
            spec(1, 2, 1, 2) | {"spectra": [[[1, 0, "1"]] * 2, []]},
            spec(2, 2, 1) | {"spectra": [[[0, 6, "1"]]]},
        ]:
            with self.assertRaises(ValueError):
                intensity.study(r)

    def test_recovered_square(self):
        raw = generate(2, 5, [1, 2, 3], {(1, 0, 0): Q(2), (0, 1, 1): Q(-1)})
        self.assertEqual(factor(intensity.study(raw))["status"], "square")


class Packets(unittest.TestCase):
    def test_exhaustive(self):
        self.assertEqual(
            designs({k: saved(k) for k in ("plan", "opened")}), saved("controls")["design"]
        )

    def test_quadratures(self):
        r = saved("quadrature")
        self.assertEqual(resilient.audit(r)["ranges"], [["1", "1"]])
        with self.assertRaises(ValueError):
            amplitude.study({"measurements": r["input"]})

    def test_nontrivial_change_of_basis(self):
        signals = [[["1", "1", "0"], ["0", "0", "1"]], [["0", "0", "-1"], ["0", "1", "0"]]]
        r = intensity.study({"names": ["x", "y"], "pairs": {"q": signals}})
        self.assertEqual(r["pairs"]["q"]["row"], ["2", "0"])

    def test_fail_closed(self):
        for signals in ([[["1", "2"]], [["0", "1"]]], [[["0", "1"]], [["0", "-1"]]]):
            with self.assertRaises(ValueError):
                intensity.study({"names": ["x"], "pairs": {"q": signals}})

    def test_geometry(self):
        for point in (
            [1, "-1", "2", "4"],
            [1, "-1", "3", "3"],
            [0, "0", "3", "4"],
            [False, "-1", "3", "4"],
        ):
            with self.assertRaises(ValueError):
                intensity.study(saved("pairs")["input"] | {"pairs": {"p": point}})

    def test_higher_contact_changes_curvature(self):
        model = saved("gravity")["input"] | {"contact_layers": 3}
        with self.assertRaisesRegex(ValueError, "квадратичные"):
            intensity.study(saved("pairs")["input"] | {"amplitude": model})

    def test_free_offsets(self):
        raw = saved("opened")["input"]
        changed = {
            name: [str(Q(v) + k) for v in pair]
            for k, (name, pair) in enumerate(raw["opened"].items())
        }
        self.assertEqual(
            resilient.study(raw | {"opened": changed})["ranges"], saved("opened")["ranges"]
        )

    def test_positive_products(self):
        source = saved("opened")["input"]
        for val, expected in ((0, "square"), (1, "pair")):
            opened = {}
            for k, p in saved("pairs")["pairs"].items():
                opened[k] = [
                    str(sum((Q(row[0]) + val * Q(row[-1])) ** 2 for row in pol))
                    for pol in p["signals"]
                ]
            self.assertEqual(
                amplitude.study({"measurements": source | {"opened": opened}})["status"], expected
            )

    def test_bad_opened(self):
        raw = saved("plan")["input"]
        for values in ("2", ["3"], [1, 2]):
            with self.assertRaises(ValueError):
                resilient.study(raw | {"opened": {"a0": values}})

    def test_bad_scan(self):
        raw = saved("plan")["input"]
        raw["scans"]["a0"][2] = "-1"
        with self.assertRaises(ValueError):
            resilient.study(raw)


class Reports(unittest.TestCase):
    def test_workflow(self):
        before = workflow.run(FLOW, "plan")
        self.assertEqual(
            workflow.run(FLOW, prior=before),
            workflow.replay(ROOT / "reports/workflow/intensity.json"),
        )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            p = Path(tmp) / "result.json"
            self.assertEqual(intensity.main([str(EX / "two.toml"), "--json", str(p)]), 0)
            self.assertTrue(commands.replay_one(p)["ok"])
            self.assertEqual(intensity.main(["--audit", str(p)]), 0)
            self.assertEqual(
                intensity.main(["--resume", str(p), "--read", str(EX / "third.toml")]), 0
            )

    def test_lean_sources(self):
        for key in LEAN:
            engine = amplitude_lean if key == "screen" else intensity_lean
            self.assertEqual(engine.certificate(saved(key)), (EX / (key + ".lean")).read_text())

    def test_reject_corruption(self):
        for name in ("left", "two", "pairs", "reference", "three"):
            r = saved(name)
            r["status"] = "other"
            with self.assertRaises(ValueError):
                intensity_lean.certificate(r)
