"""Guard against weaker conjunctions in generated Lean proof statements."""

import re
import unittest
from pathlib import Path

from physics_cas.campaign_lean import Certificates
from physics_cas.casimir_lean import facts
from physics_cas.evolve_lean import conjunction

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


class ArithmeticGroups(unittest.TestCase):
    def test_bad_first_condition_cannot_disappear(self):
        p = Certificates()
        facts(p, ["(0:ℚ) = 1", "(1:ℚ) = 2 ∨ (1:ℚ) = 1"])
        self.assertIn("(0:ℚ) = 1 ∧\n  ((1:ℚ) = 2 ∨ (1:ℚ) = 1)", p.finish())

    def test_or_cannot_swallow_following_conditions(self):
        self.assertEqual(
            conjunction(["A ∨ B", "C ∨ D", "E ∧ F"]), "(A ∨ B) ∧\n  (C ∨ D) ∧\n  E ∧ F"
        )
        self.assertEqual(conjunction(["A", "B ∨ C ∨ D", "E"]), "A ∧\n  (B ∨ C ∨ D) ∧\n  E")

    def test_binding_terms(self):
        for phrase in ["∀ a, P a", "∃ b, Q b", "x → y", "A ↔ B", "if a then C else D", r"A \/ B"]:
            self.assertEqual(conjunction([phrase, "False"]), f"({phrase}) ∧\n  False")
        self.assertEqual(conjunction(["A ∨ B"]), "A ∨ B")
        self.assertEqual(conjunction(iter(())), "")

    def test_published_decidable_groups(self):
        # Check all generated arithmetic examples, including frozen past
        # experiments, without requiring the Lean toolchain for unit tests.
        seen = 0
        for path in EXAMPLES.rglob("*.lean"):
            text = path.read_text()
            if "∨" not in text:
                continue
            for item in re.finditer(r"def claim\d+ : Prop :=\s*(.*?)(?=\n\n)", text, re.DOTALL):
                body = item[1]
                if "∨" not in body or "∧\n" not in body:
                    continue
                seen += 1
                depth = 0
                for ch in body:
                    depth += int(ch in "([{⟨") - int(ch in ")]}⟩")
                    if ch == "∨" and not depth:
                        self.fail(f"Unscoped alternative in {path.name} at offset {item.start()}")
        self.assertGreater(seen, 0)
