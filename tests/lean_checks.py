"""Integration suite. Run after scripts/setup with python -m unittest tests.lean_checks."""

import subprocess
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from physics_cas import (
    compare_lean,
    curved_lean,
    field_lean,
    frame_lean,
    measure_lean,
    synthesis_lean,
)
from physics_cas.discover import discover
from physics_cas.family import analyze
from physics_cas.lab import experiment
from physics_cas.lean import audit, generate, verify
from physics_cas.model import Model, parse_force, read_model
from physics_cas.synthesis import synthesize

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


class LeanChecks(unittest.TestCase):
    def test_mirror_proofs(self):
        from physics_cas.mirror_lean import LEMMAS
        from research.mirror_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"mirror/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_mirror_reject_false_bound(self):
        from physics_cas.mirror_lean import LEMMAS

        source = (EXAMPLES / "mirror/design.lean").read_text()
        self.assertIn("4.64/10^7", source)
        with self.assertRaisesRegex(RuntimeError, "failed|type mismatch|unsolved goals|error"):
            verify(
                source.replace("4.64/10^7", "4.64/10^6"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_origin_proofs(self):
        from physics_cas.origin_lean import LEMMAS
        from research.origin_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"origin/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_origin_reject_false_bound(self):
        from physics_cas.origin_lean import LEMMAS

        text = (EXAMPLES / "origin/toySignal.lean").read_text()
        term = "→ z ≤ (1/3 : ℝ)"
        self.assertIn(term, text)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                text.replace(term, "→ z ≤ (1/4 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_levels_proofs(self):
        from physics_cas.levels_lean import LEMMAS
        from research.levels_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"levels/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_levels_reject_false_bound(self):
        from physics_cas.levels_lean import LEMMAS

        text = (EXAMPLES / "levels/example.lean").read_text()
        term = "(-11 : ℝ) * z1 + (6 : ℝ) * z2 ≤ (0 : ℝ)"
        self.assertIn(term, text)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                text.replace(term, term.replace("-11", "-10"), 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_sourcefit_proofs(self):
        import json

        from research.sourcefit_checks import LEAN, lemmas

        for name in LEAN:
            with self.subTest(case=name):
                path = EXAMPLES.parent / f"reports/sourcefit/{name}.json"
                verify(
                    (EXAMPLES / f"sourcefit/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=lemmas(json.loads(path.read_text())),
                )

    def test_sourcefit_reject_false_product(self):
        from physics_cas.orbit_lean import LEMMAS, RELEASE_LEMMAS

        text = (EXAMPLES / "sourcefit/separated.lean").read_text()
        term = "(2 : ℝ) * z2 ≤ (6 : ℝ)"
        self.assertIn(term, text)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                text.replace(term, "(2 : ℝ) * z2 ≤ (5 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS + RELEASE_LEMMAS,
            )

    def test_remeasure_proofs(self):
        from physics_cas.orbit_lean import BAND_LEMMAS, LEMMAS
        from research.remeasure_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"remeasure/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS + BAND_LEMMAS,
                )

    def test_remeasure_reject_false_bound(self):
        from physics_cas.orbit_lean import BAND_LEMMAS, LEMMAS

        text = (EXAMPLES / "remeasure/toy.lean").read_text()
        term = "(1 : ℝ) * z1 ≤ (63/8 : ℝ)"
        self.assertIn(term, text)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                text.replace(term, "(1 : ℝ) * z1 ≤ (62/8 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS + BAND_LEMMAS,
            )

    def test_orbit_proofs(self):
        from physics_cas.orbit_lean import LEMMAS
        from research.orbit_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"orbit/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_orbit_reject_false_motion(self):
        from physics_cas.orbit_lean import LEMMAS

        src = (EXAMPLES / "orbit/toy.lean").read_text()
        self.assertIn("x0 - x0 = (0 : ℝ)", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace("x0 - x0 = (0 : ℝ)", "x0 - x0 = (1 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_calibrate_proofs(self):
        from physics_cas.calibrate_lean import LEMMAS
        from research.calibrate_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"calibrate/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_calibrate_reject_false_bound(self):
        from physics_cas.calibrate_lean import LEMMAS

        src = (EXAMPLES / "calibrate/refuted.lean").read_text()
        self.assertIn(" < 0", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(" < 0", " > 0", 1), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_coherence_proofs(self):
        from physics_cas.coherence_lean import LEMMAS
        from research.coherence_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"coherence/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_coherence_reject_false_bound(self):
        from physics_cas.coherence_lean import LEMMAS

        src = (EXAMPLES / "coherence/disproved.lean").read_text()
        self.assertIn(" < 0", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(" < 0", " > 0", 1), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_revise_proofs(self):
        from physics_cas.revise_lean import LEMMAS
        from research.revise_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"revise/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_revise_reject_false_bound(self):
        from physics_cas.revise_lean import LEMMAS

        src = (EXAMPLES / "revise/charged.lean").read_text()
        self.assertIn(" < 0", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(" < 0", " > 0", 1), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_campaign_proofs(self):
        from physics_cas.campaign_lean import LEMMAS
        from research.campaign_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"campaign/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_campaign_reject_false_closure(self):
        from physics_cas.campaign_lean import LEMMAS

        src = (EXAMPLES / "campaign/conflict.lean").read_text()
        self.assertIn(" < 0", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(" < 0", " > 0", 1), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_latent_proofs(self):
        from physics_cas.latent_lean import LEMMAS
        from research.latent_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"latent/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_latent_reject_false_bound(self):
        from physics_cas.latent_lean import LEMMAS

        src = (EXAMPLES / "latent/rank.lean").read_text()
        self.assertIn(" < 0", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(" < 0", " > 0", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_intensity_proofs(self):
        from physics_cas.amplitude_lean import LEMMAS as screen_lemmas
        from physics_cas.intensity_lean import LEMMAS
        from research.intensity_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"intensity/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=screen_lemmas if name == "screen" else LEMMAS,
                )

    def test_intensity_reject_false_identity(self):
        from physics_cas.intensity_lean import LEMMAS

        src = (EXAMPLES / "intensity/two.lean").read_text()
        value = "16*t^3*z^5"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "15*t^3*z^5", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_amplitude_proofs(self):
        from physics_cas.amplitude_lean import LEMMAS
        from research.amplitude_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"amplitude/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_amplitude_reject_false_identity(self):
        from physics_cas.amplitude_lean import LEMMAS

        src = (EXAMPLES / "amplitude/single.lean").read_text()
        value = "= (F^2/4)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "= (F^2/3)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_resilient_proofs(self):
        from physics_cas.resilient_lean import LEMMAS
        from research.resilient_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"resilient/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_resilient_reject_false_response(self):
        from physics_cas.resilient_lean import LEMMAS

        src = (EXAMPLES / "resilient/pulses.lean").read_text()
        value = "(46189/5859375 : ℝ) ≤ (1/20 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(46189/5859375 : ℝ) ≤ (0 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_collision_proofs(self):
        from physics_cas.collision_lean import LEMMAS
        from research.collision_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"collision/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_collision_reject_false_response(self):
        from physics_cas.collision_lean import LEMMAS

        src = (EXAMPLES / "collision/corrected.lean").read_text()
        value = "∧ z1 = (2 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "∧ z1 = (4 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_hidden_proofs(self):
        from physics_cas.hidden_lean import LEMMAS
        from research.hidden_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"hidden/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_hidden_reject_false_response(self):
        from physics_cas.hidden_lean import LEMMAS

        src = (EXAMPLES / "hidden/volume.lean").read_text()
        value = "z0 = (0 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "z0 = (1 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_polar_proofs(self):
        from physics_cas.polar_lean import LEMMAS
        from research.polar_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"polar/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_polar_reject_false_response(self):
        from physics_cas.polar_lean import LEMMAS

        src = (EXAMPLES / "polar/impossible.lean").read_text()
        value = "(1/100 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(0 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_atlas_proofs(self):
        from physics_cas.atlas_lean import LEMMAS
        from research.atlas_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"atlas/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_atlas_reject_wrong_calibration(self):
        from physics_cas.atlas_lean import LEMMAS

        src = (EXAMPLES / "atlas/wrong.lean").read_text()
        value = "(40 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(20 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_causality_proofs(self):
        from physics_cas.causality_lean import LEMMAS
        from research.causality_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"causality/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_causality_reject_wrong_witness(self):
        from physics_cas.causality_lean import LEMMAS

        src = (EXAMPLES / "causality/gauss.lean").read_text()
        value = "(-1/4 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(-1/3 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_extend_proofs(self):
        from physics_cas.extend_lean import LEMMAS
        from research.extend_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"extend/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_extend_reject_wrong_stiffness(self):
        from physics_cas.extend_lean import LEMMAS

        src = (EXAMPLES / "extend/transfer.lean").read_text()
        value = "(1/9 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(1/8 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_uplift_proofs(self):
        from physics_cas.uplift_lean import LEMMAS
        from research.uplift_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"uplift/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_uplift_reject_wrong_interaction(self):
        from physics_cas.uplift_lean import LEMMAS

        src = (EXAMPLES / "uplift/minimal.lean").read_text()
        value = "(-3 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(-4 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_channels_proofs(self):
        from physics_cas.channels_lean import LEMMAS
        from research.channels_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"channels/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_channels_reject_wrong_weight(self):
        from physics_cas.channels_lean import LEMMAS

        src = (EXAMPLES / "channels/ladder.lean").read_text()
        value = "(1/280 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(1/281 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_duality_proofs(self):
        from physics_cas.duality_lean import LEMMAS
        from research.duality_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"duality/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_duality_reject_wrong_scale(self):
        from physics_cas.duality_lean import LEMMAS

        src = (EXAMPLES / "duality/blind.lean").read_text()
        value = "(-11/175 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(-11/174 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_index_proofs(self):
        from physics_cas.index_lean import LEMMAS
        from research.index_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"index/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_index_reject_wrong_response(self):
        from physics_cas.index_lean import LEMMAS

        src = (EXAMPLES / "index/upper.lean").read_text()
        value = "(104511641577/100000000 : ℝ)"
        self.assertIn(value, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(value, "(10 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_implicit_proofs(self):
        from physics_cas.implicit_lean import LEMMAS
        from research.implicit_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"implicit/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_implicit_reject_wrong_threshold_witness(self):
        from physics_cas.implicit_lean import LEMMAS

        src = (EXAMPLES / "implicit/threshold.lean").read_text()
        self.assertIn("(5591/5000 : ℝ)", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace("(5591/5000 : ℝ)", "(11/10 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_tube_proofs(self):
        from physics_cas.tube_lean import LEMMAS
        from research.tube_checks import FIELDS, LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"tube/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        for name in FIELDS:
            with self.subTest(case=name):
                verify((EXAMPLES / f"tube/{name}.lean").read_text(), theorem=curved_lean.THEOREM)

    def test_tube_reject_wrong_mixture(self):
        from physics_cas.tube_lean import LEMMAS

        src = (EXAMPLES / "tube/mixed.lean").read_text()
        self.assertIn("(11/336 : ℝ)", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace("(11/336 : ℝ)", "(1/30 : ℝ)"),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_optics_proofs(self):
        from physics_cas.optics_lean import LEMMAS
        from research.optics_checks import LEAN

        for name in (*LEAN, "rival"):
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"optics/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        verify((EXAMPLES / "optics/fields.lean").read_text(), theorem=field_lean.THEOREM)

    def test_optics_reject_rival_outside_error(self):
        from physics_cas.optics_lean import LEMMAS

        src = (EXAMPLES / "optics/rival.lean").read_text()
        self.assertIn("(501/500 : ℚ)^1", src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace("(501/500 : ℚ)^1", "(502/500 : ℚ)^1", 2),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_scatter_proofs(self):
        from physics_cas.scatter_lean import LEMMAS
        from research.scatter_checks import FIELDS, LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"scatter/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        for name in FIELDS:
            with self.subTest(case=name):
                verify((EXAMPLES / f"scatter/{name}.lean").read_text(), theorem=field_lean.THEOREM)

    def test_scatter_reject_flipped_phase(self):
        from physics_cas.scatter_lean import LEMMAS

        src = (EXAMPLES / "scatter/pair.lean").read_text()
        key = "|y-(-4/5 : ℝ)|"
        self.assertIn(key, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(key, "|y-(4/5 : ℝ)|"), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_power_proofs(self):
        from physics_cas.power_lean import LEMMAS
        from research.power_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"power/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_power_reject_wrong_gain(self):
        from physics_cas.power_lean import LEMMAS

        src = (EXAMPLES / "power/phase.lean").read_text()
        before = "(-1 : ℝ) * z0 ≤ (-1/2 : ℝ)"
        self.assertIn(before, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(before, "(-1 : ℝ) * z0 ≤ (0 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_response_proofs(self):
        from physics_cas.response_lean import LEMMAS
        from research.response_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"response/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_response_reject_wrong_interval(self):
        from physics_cas.response_lean import LEMMAS

        src = (EXAMPLES / "response/opened.lean").read_text()
        lo = "(343017666138345573/38215669022135000 : ℝ) ≤"
        self.assertIn(lo, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(lo, "(0 : ℝ) ≤", 1), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_waves_proofs(self):
        from physics_cas.waves_lean import LEMMAS
        from research.waves_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"waves/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        verify((EXAMPLES / "waves/mode.lean").read_text())

    def test_waves_reject_false_bound(self):
        from physics_cas.waves_lean import LEMMAS

        src = (EXAMPLES / "waves/checked.lean").read_text()
        bound = "≤ (234503/7500000 : ℝ)"
        self.assertIn(bound, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(bound, "≤ (0 : ℝ)", 1), theorem=synthesis_lean.THEOREM, also=LEMMAS)

    def test_enclose_proofs(self):
        from physics_cas.enclose_lean import LEMMAS
        from research.enclose_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"enclose/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_enclose_reject_false_distance(self):
        from physics_cas.enclose_lean import LEMMAS

        src = (EXAMPLES / "enclose/joint.lean").read_text()
        bound = "< (1334618233/100000000 : ℝ)"
        self.assertIn(bound, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(bound, "< (13 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_drive_proofs(self):
        from physics_cas.drive_lean import LEMMAS
        from research.drive_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"drive/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_drive_reject_false_floor(self):
        from physics_cas.drive_lean import LEMMAS

        src = (EXAMPLES / "drive/training.lean").read_text()
        floor = "(528641262/72752425709 : ℝ) ≤ e"
        self.assertIn(floor, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(floor, "(1 : ℝ) ≤ e", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_passive_proofs(self):
        from physics_cas.passive_lean import LEMMAS
        from research.passive_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"passive/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_passive_reject_altered_strain(self):
        from physics_cas.passive_lean import LEMMAS

        src = (EXAMPLES / "passive/peak.lean").read_text()
        peak = "(1226369865546967697/1000000000000000000 : ℝ) - y0 0"
        self.assertIn(peak, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(peak, "(0 : ℝ) - y0 0", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_feedback_proofs(self):
        from physics_cas.feedback_lean import LEMMAS
        from research.feedback_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"feedback/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        verify((EXAMPLES / "feedback/free.lean").read_text())

    def test_feedback_reject_false_limit(self):
        from physics_cas.feedback_lean import LEMMAS

        src = (EXAMPLES / "feedback/echo.lean").read_text()
        lower = "(570130963347428567334637609/123639867921383833600000000 : ℝ) ≤ b*c"
        self.assertIn(lower, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(lower, "(6 : ℝ) ≤ b*c", 1),
                theorem=synthesis_lean.THEOREM,
                also=LEMMAS,
            )

    def test_transport_proofs(self):
        from physics_cas.transport_lean import LEMMAS
        from research.transport_checks import LEAN

        for name in LEAN:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"transport/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_transport_reject_weak_data(self):
        src = (EXAMPLES / "transport/bao.lean").read_text()
        bound = " (547/25 : ℝ) (3451/200 : ℝ)"
        self.assertIn(bound, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(bound, " (24 : ℝ) (3451/200 : ℝ)", 1), theorem=synthesis_lean.THEOREM
            )

    def test_profile_proofs(self):
        from physics_cas.profile_lean import LEMMAS
        from research.profile_checks import CASES

        for name in CASES:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"profile/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_profile_reject_false_limit(self):
        src = (EXAMPLES / "profile/ngc.lean").read_text()
        limit = "≤ (-12893793729169/33610596062539 : ℝ)"
        self.assertIn(limit, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(
                src.replace(limit, "≤ (-12893793729170/33610596062539 : ℝ)", 1),
                theorem=synthesis_lean.THEOREM,
            )

    def test_resolve_proofs(self):
        from physics_cas.resolve_lean import LEMMAS
        from research.resolve_checks import CASES

        for name in CASES:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"resolve/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_resolve_reject_false_limit(self):
        src = (EXAMPLES / "resolve/lunar.lean").read_text()
        limit = "≤ (4389/17800 : ℝ)"
        self.assertIn(limit, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(limit, "≤ (4388/17800 : ℝ)", 1), theorem=synthesis_lean.THEOREM)

    def test_repair_proofs(self):
        from physics_cas.repair_lean import LEMMAS
        from research.repair_checks import CASES

        for name in CASES:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"repair/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        verify((EXAMPLES / "repair/flow.lean").read_text())

    def test_repair_reject_false_endpoint(self):
        src = (EXAMPLES / "repair/doublets.lean").read_text()
        target = "≤ (175504512 : ℝ)"
        self.assertIn(target, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(target, "≤ (175504511 : ℝ)", 1), theorem=synthesis_lean.THEOREM)

    def test_bridge_proofs(self):
        from physics_cas.bridge_lean import LEMMAS
        from research.bridge_checks import CASES, FLOWS

        for name in CASES:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"bridge/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        for name in FLOWS:
            verify((EXAMPLES / f"bridge/{name}.lean").read_text())

    def test_bridge_reject_false_rectangle(self):
        src = (EXAMPLES / "bridge/lines.lean").read_text()
        target = "(4752464341513375776530216425/4752464316328304253530115799 : ℝ) ≤ R^2"
        self.assertIn(target, src)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error"):
            verify(src.replace(target, "(2 : ℝ) ≤ R^2", 1), theorem=synthesis_lean.THEOREM)

    def test_universal_proofs(self):
        from physics_cas.universal_lean import LEMMAS
        from research.universal_checks import CASES

        for name in CASES:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"universal/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_universal_reject_false_membership(self):
        src = (EXAMPLES / "universal/transfer.lean").read_text()
        bound = "(16/25 : ℝ) ≤ (1 : ℝ)"
        self.assertIn(bound, src)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False|failed"):
            verify(src.replace(bound, "(26/25 : ℝ) ≤ (1 : ℝ)", 1), theorem=synthesis_lean.THEOREM)

    def test_scaling_proofs(self):
        from physics_cas.scaling_lean import LEMMAS
        from research.scaling_checks import CASES

        for name in CASES:
            with self.subTest(case=name):
                verify(
                    (EXAMPLES / f"scaling/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )
        verify((EXAMPLES / "scaling/response.lean").read_text())

    def test_scaling_reject_false_exclusion(self):
        src = (EXAMPLES / "scaling/fields.lean").read_text()
        bound = "(17/8 : ℝ) ≤ c ∧ c ≤ (13/12 : ℝ)"
        self.assertIn(bound, src)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False|failed"):
            verify(
                src.replace(bound, "(1 : ℝ) ≤ c ∧ c ≤ (2 : ℝ)", 1), theorem=synthesis_lean.THEOREM
            )

    def test_continuation_certificates(self):
        from research.continuation_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(case=name):
                src = (EXAMPLES / f"continuation/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {k}\n" for k in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_continuation_reject_false_witness(self):
        src = (EXAMPLES / "continuation/recover.lean").read_text()
        edge = "≤ (30469/50000 : ℝ)"
        self.assertIn(edge, src)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False"):
            verify(src.replace(edge, "≤ (0 : ℝ)"), theorem=synthesis_lean.THEOREM)

    def test_relation_certificates(self):
        from research.relation_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(case=name):
                src = (EXAMPLES / f"relations/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {k}\n" for k in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_relation_reject_false_gap(self):
        src = (EXAMPLES / "relations/pair.lean").read_text()
        gap = "(-113/650 : ℝ) < (-51/325 : ℝ)"
        self.assertIn(gap, src)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False"):
            verify(src.replace(gap, "(0 : ℝ) < (-51/325 : ℝ)", 1), theorem=synthesis_lean.THEOREM)

    def test_probe_certificates(self):
        from research.probes_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(case=name):
                src = (EXAMPLES / f"probes/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_probe_reject_false_radius_and_prediction(self):
        import json

        src = (EXAMPLES / "probes/pion.lean").read_text()
        link = json.loads((EXAMPLES.parent / "reports/probes/pion.json").read_text())["probes"][
            "link"
        ]
        for value in (link["slope"]["chord"]["upper"], link["second"]["holdout"][0]["prediction"]):
            with self.subTest(value=value):
                self.assertIn(value, src)
                with self.assertRaisesRegex(
                    RuntimeError, "unsolved goals|⊢ False|linear_combination|⊢ [0-9]+ / [0-9]+ ≤ 0"
                ):
                    verify(src.replace(value, "0", 1), theorem=synthesis_lean.THEOREM)

    def test_structure_certificates(self):
        from research.structure_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(case=name):
                src = (EXAMPLES / f"structure/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_structure_reject_false_forecasts(self):
        src = (EXAMPLES / "structure/nonlocal.lean").read_text()
        for bound in ("-3864969/3355443200", "243/132382720"):
            with self.subTest(bound=bound):
                self.assertIn(bound, src)
                with self.assertRaisesRegex(
                    RuntimeError,
                    "⊢ [0-9]+ / [0-9]+ ≤ 0|type mismatch|linear_combination|Type mismatch",
                ):
                    verify(
                        src.replace(bound, "-1" if bound.startswith("-") else "1", 1),
                        theorem=synthesis_lean.THEOREM,
                    )

    def test_portal_certificates(self):
        from research.portals_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(case=name):
                src = (EXAMPLES / f"portals/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_portal_reject_tampered_bands(self):
        for name, replacement in (("cubic", "0"), ("chen", "41")):
            with self.subTest(case=name):
                src = (EXAMPLES / f"portals/{name}.lean").read_text()
                self.assertIn("(40 : ℝ)", src)
                with self.assertRaisesRegex(
                    RuntimeError, "unsolved goals|⊢ False|linear_combination|⊢ z9"
                ):
                    verify(
                        src.replace("(40 : ℝ)", f"({replacement} : ℝ)"),
                        theorem=synthesis_lean.THEOREM,
                    )

    def test_transfer_certificate(self):
        from research.transfer_checks import LEMMAS

        src = (EXAMPLES / "transfer/chen.lean").read_text()
        verify(
            src + "".join(f"#print axioms {n}\n" for n in LEMMAS),
            theorem=synthesis_lean.THEOREM,
            also=LEMMAS,
        )

    def test_transfer_reject_stronger_claims(self):
        src = (EXAMPLES / "transfer/chen.lean").read_text()
        for old, new in (("587/20000", "1/100"), ("4841009/100000", "49"), ("105431/6250", "16")):
            with self.subTest(value=new):
                self.assertEqual(src.count(old), 1)
                with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False"):
                    verify(src.replace(old, new), theorem=synthesis_lean.THEOREM)

    def test_mixtures_certificates(self):
        from research.mixtures_checks import FORMAL, LEMMAS

        for name in FORMAL:
            with self.subTest(case=name):
                src = (EXAMPLES / f"mixtures/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_mixtures_reject_stronger_threshold(self):
        src = (EXAMPLES / "mixtures/finite.lean").read_text()
        self.assertEqual(src.count("1187441/100000"), 2)
        wrong = src.replace("1187441/100000", "12")
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_mixtures_reject_smaller_witness(self):
        src = (EXAMPLES / "mixtures/finite.lean").read_text()
        self.assertEqual(src.count("593721/50000"), 1)
        wrong = src.replace("593721/50000", "11")
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_layered_certificates(self):
        from research.layered_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(case=name):
                src = (EXAMPLES / f"layered/{name}.lean").read_text()
                verify(
                    src + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                    theorem=synthesis_lean.THEOREM,
                    also=LEMMAS,
                )

    def test_layered_reject_stronger_limit(self):
        src = (EXAMPLES / "layered/decca.lean").read_text()
        self.assertEqual(src.count("2776377/25000"), 2)
        wrong = src.replace("2776377/25000", "110")
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|⊢ False"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_layered_exact_expression(self):
        from physics_cas import exchange
        from research.layered_checks import experiment

        data = experiment("irregular")
        data["layered"]["window_nm"][0] = "1"
        verify(exchange.experiment(data).certificate(), theorem=synthesis_lean.THEOREM)

    def test_spectra_certificates(self):
        from research.spectra_checks import CASES, LEMMAS

        root = EXAMPLES / "spectra"
        for name in CASES:
            with self.subTest(model=name):
                verify((root / f"{name}.lean").read_text(), theorem=synthesis_lean.THEOREM)
        verify((root / "Three.lean").read_text(), theorem="Spectra.fifty_six", also=LEMMAS)
        verify(
            (root / "Inverse.lean").read_text(), theorem="Portal.classify", also=("Portal.regular",)
        )

    def test_spectra_reject_stronger_bound(self):
        source = (EXAMPLES / "spectra/Three.lean").read_text()
        wrong = source.replace("≤ 56 * err", "≤ 20 * err", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Spectra.fifty_six")

    def test_spectra_reject_wrong_portal(self):
        source = (EXAMPLES / "spectra/Inverse.lean").read_text()
        wrong = source.replace("a = 43/16", "a = 42/16", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Portal.classify")

    def test_currents_certificates(self):
        from research.currents_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(model=name):
                verify(
                    (EXAMPLES / f"currents/{name}.lean").read_text(), theorem=synthesis_lean.THEOREM
                )
        verify(
            (EXAMPLES / "currents/Classification.lean").read_text(),
            theorem="Currents.paired",
            also=LEMMAS,
        )

    def test_currents_reject_bad_branch(self):
        source = (EXAMPLES / "currents/Classification.lean").read_text()
        wrong = source.replace("a = 4*l", "a = 5*l", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Currents.paired")

    def test_currents_reject_bad_parameter(self):
        source = (EXAMPLES / "currents/binding.lean").read_text()
        wrong = source.replace("→ k = (0 : ℝ)", "→ k = (1 : ℝ)", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_mediators_certificates(self):
        from research.mediators_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(model=name):
                verify(
                    (EXAMPLES / f"mediators/{name}.lean").read_text(),
                    theorem=synthesis_lean.THEOREM,
                )
        verify(
            (EXAMPLES / "mediators/Bound.lean").read_text(), theorem="Mediators.blind", also=LEMMAS
        )

    def test_mediators_reject_sign(self):
        source = (EXAMPLES / "mediators/Bound.lean").read_text()
        wrong = source.replace("(d * (-q))", "(d * q)", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Mediators.parity")

    def test_mediators_reject_false_upper_bound(self):
        source = (EXAMPLES / "mediators/robust.lean").read_text()
        wrong = source.replace("(20000366421/1000000000000000 : ℝ)", "(1/100000 : ℝ)", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_network_certificates(self):
        from research.network_checks import CASES, LEMMAS

        for name in CASES:
            with self.subTest(model=name):
                source = (EXAMPLES / f"network/{name}.lean").read_text()
                verify(source, theorem=synthesis_lean.THEOREM)
        verify(
            (EXAMPLES / "network/Reciprocity.lean").read_text(),
            theorem="Network.bounds",
            also=LEMMAS,
        )

    def test_network_reject_false_reciprocal(self):
        source = (EXAMPLES / "network/Reciprocity.lean").read_text()
        wrong = source.replace("158111/16233 *", "158110/16233 *", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Network.lunar")

    def test_network_reject_tighter_bound(self):
        source = (EXAMPLES / "network/Reciprocity.lean").read_text()
        wrong = source.replace("-90248617/421310", "-90248616/421310", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Network.bounds")

    def test_matter_certificates(self):
        for name in ("solar", "design", "alloys", "four", "two", "impossible"):
            with self.subTest(model=name):
                source = (EXAMPLES / f"matter/{name}.lean").read_text()
                verify(source, theorem=synthesis_lean.THEOREM)
        verify(
            (EXAMPLES / "matter/Bounds.lean").read_text(),
            theorem="Matter.many",
            also=("Matter.single", "Matter.contrast", "Matter.invariant"),
        )

    def test_matter_reject_charge_sign(self):
        source = (EXAMPLES / "matter/Bounds.lean").read_text()
        wrong = source.replace("b - a = -89/2500*x", "b - a = 89/2500*x", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|error:"):
            verify(wrong, theorem="Matter.single")

    def test_matter_reject_tightened_limit(self):
        source = (EXAMPLES / "matter/solar.lean").read_text()
        wrong = source.replace("(186900000/706711 : ℝ)", "(186899999/706711 : ℝ)", 1)
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_exchange_certificates(self):
        for name in ("solar", "crossed", "extended"):
            with self.subTest(model=name):
                verify(
                    (EXAMPLES / f"exchange/{name}.lean").read_text(), theorem=synthesis_lean.THEOREM
                )
        verify(
            (EXAMPLES / "exchange/Bridge.lean").read_text(),
            theorem="Exchange.threshold",
            also=("Exchange.chart", "Exchange.normalization", "Exchange.invariant"),
        )

    def test_exchange_reject_wrong_minors(self):
        source = (EXAMPLES / "exchange/solar.lean").read_text()
        wrong = source.replace("(165000 : ℝ)", "(-165000 : ℝ)", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|ring failed"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_exchange_reject_tightened_forecast(self):
        source = (EXAMPLES / "exchange/solar.lean").read_text()
        wrong = source.replace("(715575/6184 : ℝ)", "(715574/6184 : ℝ)", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals|failed"):
            verify(wrong, theorem=synthesis_lean.THEOREM)

    def test_adaptive_limits(self):
        for name in ("sky", "spectrum"):
            with self.subTest(model=name):
                source = (EXAMPLES / "adaptive" / f"{name}.lean").read_text()
                verify(source, theorem=measure_lean.THEOREM)

    def test_adaptive_wrong_switch(self):
        source = (EXAMPLES / "adaptive/sky.lean").read_text()
        wrong = source.replace("then p3 else p6", "then p6 else p3")
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "linarith|unsolved goals|failed"):
            verify(wrong, theorem=measure_lean.THEOREM)

    def test_families_certificates(self):
        for name in ("lines", "islands", "couplings", "bao", "wide"):
            with self.subTest(model=name):
                source = (EXAMPLES / "families" / f"{name}.lean").read_text()
                verify(source, theorem=measure_lean.THEOREM)

    def test_families_overstated_cost(self):
        source = (EXAMPLES / "families/bao.lean").read_text()
        wrong = source.replace("3 ≤ 1 * p0", "4 ≤ 1 * p0")
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "omega"):
            verify(wrong, theorem=measure_lean.THEOREM)

    def test_families_wrong_winner(self):
        source = (EXAMPLES / "families/bao.lean").read_text()
        wrong = source.replace("1 ≤ p3 ∧ 1 ≤ p4 ∧ 1 ≤ p7", "1 ≤ p2 ∧ 1 ≤ p4 ∧ 1 ≤ p7")
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "omega"):
            verify(wrong, theorem=measure_lean.THEOREM)

    def test_joint_certificates(self):
        for name in ("dilaton", "gradient", "discovery", "linear", "fall"):
            with self.subTest(model=name):
                source = (EXAMPLES / "joint" / f"{name}.lean").read_text()
                verify(source, theorem=measure_lean.THEOREM)

    def test_joint_solar_threshold(self):
        source = (EXAMPLES / "joint/Solar.lean").read_text()
        verify(
            source,
            theorem="Solar.threshold",
            also=("Solar.eliminate", "Solar.range", "Solar.endpoints"),
        )
        wrong = source.replace("126393000/181473929", "126393001/181473929")
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|contradiction"):
            verify(wrong, theorem="Solar.threshold")

    def test_joint_reject_narrowed_strip(self):
        source = (EXAMPLES / "joint/dilaton.lean").read_text()
        wrong = source.replace("check envelope1 79845215880 =", "check envelope1 79845215879 =")
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|false"):
            verify(wrong, theorem=measure_lean.THEOREM)

    def test_measurements(self):
        for name in ("exchange", "drift", "retained", "modes", "coupling"):
            with self.subTest(model=name):
                source = (EXAMPLES / "measure" / f"{name}.lean").read_text()
                verify(source, theorem=measure_lean.THEOREM)

    def test_reject_overconfident_diameter(self):
        source = (EXAMPLES / "measure/coupling.lean").read_text()
        wrong = source.replace("check envelope1 32 =", "check envelope1 31 =", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|false"):
            verify(wrong, theorem=measure_lean.THEOREM)

    def test_radial_formal_series(self):
        from research.radial_checks import verify_lemmas

        verify_lemmas()

    def test_radial_reject_wrong_leading_term(self):
        source = (EXAMPLES / "radial/Inverse.lean").read_text()
        wrong = source.replace("-4*r*u*a", "-3*r*u*a", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals"):
            verify(wrong, theorem="Radial.response")

    def test_frame_double_pole(self):
        verify((EXAMPLES / "frames/DoublePole.lean").read_text(), theorem="Frames.doublePole")

    def test_frame_certificates(self):
        for name in ("dimension", "response", "tuned", "implicit", "conformal"):
            with self.subTest(model=name):
                verify(
                    (EXAMPLES / "frames" / f"{name}.lean").read_text(), theorem=frame_lean.THEOREM
                )

    def test_frame_reject_changed_kinetic_term(self):
        source = (EXAMPLES / "frames/dimension.lean").read_text()
        wrong = source.replace("(45 : ℝ)", "(44 : ℝ)", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(
            RuntimeError, "failed|unsolved goals|not a valid ring|mismatch"
        ):
            verify(wrong, theorem=frame_lean.THEOREM)

    def test_comparison_certificates(self):
        for name in ("response", "dimension", "hair", "Trace"):
            with self.subTest(model=name):
                theorem = "Response.identifiable" if name == "Trace" else compare_lean.THEOREM
                verify((EXAMPLES / "compare" / f"{name}.lean").read_text(), theorem=theorem)

    def test_comparison_reject_excessive_error(self):
        source = (EXAMPLES / "compare/response.lean").read_text()
        wrong = source.replace("(1/20 : ℝ)", "(1/10 : ℝ)")
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "failed|unsolved goals|contradiction"):
            verify(wrong, theorem=compare_lean.THEOREM)

    def test_curved_reports(self):
        for name in ("dyon", "melvin", "hair", "HigherPole"):
            with self.subTest(model=name):
                theorem = "Curved.higherPole" if name == "HigherPole" else curved_lean.THEOREM
                verify((EXAMPLES / "curved" / f"{name}.lean").read_text(), theorem=theorem)

    def test_curved_reject_wrong_charge(self):
        src = (EXAMPLES / "curved" / "dyon.lean").read_text()
        wrong = src.replace("(-1 : ℝ) * (p_Q ^ 2)", "(-2 : ℝ) * (p_Q ^ 2)", 1)
        self.assertNotEqual(wrong, src)
        with self.assertRaisesRegex(
            RuntimeError, "failed|unsolved goals|not a valid ring|is not true"
        ):
            verify(wrong, theorem=curved_lean.THEOREM)

    def test_field_reports(self):
        for name in ("wave", "spin2", "matter", "matter_1", "matter_2", "matter_3"):
            with self.subTest(example=name):
                source = (EXAMPLES / "field" / f"{name}.lean").read_text()
                if name != "spin2":
                    self.assertIn("#print axioms Generated.currentConstraints", source)
                verify(source, theorem=field_lean.THEOREM)

    def test_field_derivative_and_constraint_rejections(self):
        source = (EXAMPLES / "field" / "wave.lean").read_text()
        for term, replacement in (
            ("probe p_u_t p_u_t_t", "probe p_u_t p_u_x_x"),
            ("(h1 : (1 : ℝ) * w1 = 0)", "(h1 : (1 : ℝ) * w1 = 1)"),
        ):
            wrong = source.replace(term, replacement, 1)
            self.assertNotEqual(wrong, source)
            with self.assertRaisesRegex(
                RuntimeError, "failed|unsolved goals|not a valid ring|is not true"
            ):
                verify(wrong, theorem=field_lean.THEOREM)

    def test_synthesis_reports(self):
        for name in ("orbit", "first_probe", "recovered", "free_fall"):
            with self.subTest(model=name):
                proof = (EXAMPLES / "synth" / f"{name}.lean").read_text(encoding="utf-8")
                verify(proof, theorem=synthesis_lean.THEOREM)
        verify((EXAMPLES / "synth" / "integrals.lean").read_text(encoding="utf-8"))

    def test_synthesis_extremal_witness_and_contradiction(self):
        spec = {
            "kind": "response",
            "variables": ["x"],
            "outputs": ["y"],
            "term": [{"name": "a", "vector": {"y": "x"}}],
        }
        verify(synthesis_lean.generate(synthesize(spec)), theorem=synthesis_lean.THEOREM)
        spec["observation"] = [
            {"name": "A", "output": "y", "at": {"x": "1"}, "interval": ["1", "3"]}
        ]
        proof = synthesis_lean.generate(synthesize(spec))
        verify(proof, theorem=synthesis_lean.THEOREM)
        wrong = proof.replace("≤ (3 : ℝ)) ∧", "≤ (2 : ℝ)) ∧", 1)
        self.assertNotEqual(proof, wrong)
        with self.assertRaisesRegex(RuntimeError, "(?i)failed|unsolved goals|not equal"):
            verify(wrong, theorem=synthesis_lean.THEOREM)
        spec["observation"].append({"name": "B", "output": "y", "at": {"x": "1"}, "value": "4"})
        verify(synthesis_lean.generate(synthesize(spec)), theorem=synthesis_lean.THEOREM)

    def test_variational_reports(self):
        for name in (
            "magnetic",
            "symmetric",
            "recovered",
            "monopole",
            "monopole_special",
            "monopole_chart",
        ):
            with self.subTest(model=name):
                source = (EXAMPLES / "action" / f"{name}.lean").read_text()
                if name not in ("monopole", "monopole_special"):
                    self.assertIn("#print axioms Generated.variation", source)
                verify(source)

    def test_variational_wrong_force(self):
        source = (EXAMPLES / "action" / "magnetic.lean").read_text()
        wrong = source.replace(
            "q_vx.rate u) - (p_B * (q_vy.value u))", "q_vx.rate u) + (p_B * (q_vy.value u))"
        )
        self.assertNotEqual(wrong, source)
        self.assertEqual(
            source.split("theorem conservation")[1], wrong.split("theorem conservation")[1]
        )
        with self.assertRaisesRegex(RuntimeError, "ring.*failed|unsolved goals|not a valid ring"):
            verify(wrong)

    def test_lab_radial_multiplier(self):
        model = {
            "kind": "flow",
            "variables": ["x", "y", "z"],
            "rates": ["x/r", "y/r", "1"],
            "radius": ["x", "y"],
            "extra": ["z-r"],
        }
        proof = experiment(model).certificate()
        self.assertIn("* hr u hu", proof)
        verify(proof)

    def test_lab_reject_changed_dynamics(self):
        proof = (EXAMPLES / "lab" / "restore_rotation.lean").read_text(encoding="utf-8")
        wrong = proof.replace("(-1 : ℝ) * p_a", "(1 : ℝ) * p_a", 1)
        self.assertNotEqual(wrong, proof)
        with self.assertRaisesRegex(RuntimeError, "ring.*failed|unsolved goals|not a valid ring"):
            verify(wrong)

    def test_lab_conservation(self):
        for name in ("restore_rotation", "quadratic_flow", "hyperbolic", "point_lift"):
            with self.subTest(model=name):
                verify((EXAMPLES / "lab" / f"{name}.lean").read_text(encoding="utf-8"))
        verify(
            experiment(
                {"kind": "flow", "variables": ["x"], "rates": ["0"], "degree": 1}
            ).certificate()
        )

    def test_replay(self):
        for model_name in ("duffing", "harmonic", "quintic", "free", "drag"):
            with self.subTest(model=model_name):
                model = read_model(EXAMPLES / f"{model_name}.toml")
                source = generate(model, discover(model).invariants)
                verify(source)

    def test_all_powers_at_degree_limit(self):
        model = replace(read_model(EXAMPLES / "drag.toml"), degree=8)
        result = discover(model)
        self.assertEqual(result.nullity, 8)
        source = generate(model, result.invariants)
        self.assertIn("(integral8 m p_gamma x v).value t", source)
        verify(source)

    def test_planar_discovery(self):
        model = read_model(EXAMPLES / "central.toml")
        for momenta, degree in ((False, 2), (True, 2), (False, 4)):
            with self.subTest(momenta=momenta, degree=degree):
                case = replace(model, degree=degree)
                found = discover(case, momenta=momenta)
                verify(generate(case, found.invariants))

    def test_reject_noncentral_conservation(self):
        radial = read_model(EXAMPLES / "central.toml")
        broken = read_model(EXAMPLES / "anisotropic.toml")
        angular = discover(radial, momenta=True).invariant
        with self.assertRaisesRegex(RuntimeError, "unsolved goals"):
            verify(generate(broken, angular))

    def test_inverse_radius_and_field_branch(self):
        kepler = read_model(EXAMPLES / "kepler.toml")
        verify(generate(kepler, discover(kepler).invariants))
        model = read_model(EXAMPLES / "fields.toml")
        family = analyze(model, "magnetic")
        verify(generate(model, family.generic.invariants))
        (branch,) = family.branches
        verify(generate(branch.model, branch.result.invariants))

    def test_reject_wrong_radius_certificate(self):
        source = (EXAMPLES / "Kepler.lean").read_text()
        wrong = source.replace("(-1) * m * p_g * (vx.value u)", "(1) * m * p_g * (vx.value u)", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "ring failed|unsolved goals"):
            verify(wrong)

    def test_poisson_relations(self):
        for name in ("Kepler", "Oscillator", "Resonance", "Fields"):
            with self.subTest(name=name):
                source = (EXAMPLES / f"{name}Poisson.lean").read_text()
                self.assertIn("#print axioms Generated.poissonRelations", source)
                verify(source)

    def test_magnetic_lemmas(self):
        root = EXAMPLES.parent
        subprocess.run(
            [root / "scripts/lake", "build", "PhysicsCAS", "PhysicsCAS.Magnetic"],
            cwd=root,
            check=True,
            capture_output=True,
        )
        result = subprocess.run(
            [root / "scripts/lake", "env", "lean", "examples/MagneticRigidity.lean"],
            cwd=root,
            capture_output=True,
            text=True,
            check=True,
        )
        for name in ("gradients_vanish", "angular_branches"):
            audit(result.stdout, "MagneticRigidity." + name)

        for name in (
            "Cubic.interpolate",
            "transport",
            "IntegralOn.equations",
            "IntegralOn.compatible",
            "IntegralOn.tangent",
            "necessary_dependence",
            "rigidity_of_dense",
            "rigidity_of_patch_obstruction",
            "Local.Column.relation",
            "Local.rank_two_impossible",
            "Local.rank_one_derivative",
            "Local.rank_one_impossible",
        ):
            audit(result.stdout, "PhysicsCAS.Magnetic." + name)

    def test_reject_wrong_transport_sign(self):
        root = EXAMPLES.parent
        source = (root / "PhysicsCAS/Magnetic/Transport.lean").read_text()
        wrong = source.replace("D X I.u z + I.T z * B z", "D X I.u z - I.T z * B z", 1)
        self.assertNotEqual(source, wrong)
        self.assert_lean_rejects(wrong)

    def test_reject_wrong_local_obstructions(self):
        source = (EXAMPLES.parent / "PhysicsCAS/Magnetic/Local.lean").read_text()
        for old, new in [
            ("6*a + 8*conj a", "6*a - 8*conj a"),
            ("f z * (3*c + conj c) * (2*c + conj c)", "f z * (3*c + conj c) * (2*c - conj c)"),
        ]:
            with self.subTest(formula=old):
                wrong = source.replace(old, new, 1)
                self.assertNotEqual(wrong, source)
                self.assert_lean_rejects(wrong)

    def assert_lean_rejects(self, wrong):
        root = EXAMPLES.parent
        with tempfile.TemporaryDirectory(dir=root / ".lake") as tmp:
            path = Path(tmp) / "WrongMagnetic.lean"
            path.write_text(wrong)
            result = subprocess.run(
                [root / "scripts/lake", "env", "lean", path.relative_to(root)],
                check=False,
                cwd=root,
                text=True,
                capture_output=True,
            )
        self.assertNotEqual(result.returncode, 0)
        self.assertRegex(result.stdout, "unsolved goals|ring failed")

    def test_reject_wrong_bracket_sign(self):
        source = (EXAMPLES / "KeplerPoisson.lean").read_text()
        wrong = source.replace("I2 I3 = I4.val", "I2 I3 = -I4.val", 1)
        self.assertNotEqual(source, wrong)
        with self.assertRaisesRegex(RuntimeError, "ring failed|unsolved goals"):
            verify(wrong)

    def test_velocity_dependent_forces(self):
        for model in (
            read_model(EXAMPLES / "radial_drag.toml"),
            Model(*parse_force(["-a*vx", "-b*vy - k*y"]), 1, {}),
            Model(*parse_force(["-b*vx", "0"]), 1, {}),
        ):
            with self.subTest(force=model.force):
                verify(generate(model, discover(model, momenta=True).invariants))

    def test_reject_wrong_coefficient(self):
        proof = (EXAMPLES / "Duffing.lean").read_text()
        wrong = proof.replace("scale (2)", "scale (3)", 1)
        self.assertNotEqual(wrong, proof)
        with self.assertRaisesRegex(RuntimeError, "unsolved goals"):
            verify(wrong)

    def test_reject_wrong_higher_integral(self):
        proof = (EXAMPLES / "Drag.lean").read_text()
        wrong = proof.replace(
            "times (integral2 m p_gamma x v) (integral1 m p_gamma x v)",
            "times (integral2 m p_gamma x v) (times (param M𝓭 m) v)",
        )
        self.assertNotEqual(wrong, proof)
        with self.assertRaisesRegex(RuntimeError, "(?i)type mismatch"):
            verify(wrong)

    def test_reject_wrong_units(self):
        proof = (EXAMPLES / "Duffing.lean").read_text()
        wrong = proof.replace("L𝓭⁻¹ * L𝓭⁻¹ * ", "")
        self.assertNotEqual(wrong, proof)
        with self.assertRaisesRegex(RuntimeError, "(?i)type mismatch"):
            verify(wrong)


if __name__ == "__main__":
    unittest.main()
