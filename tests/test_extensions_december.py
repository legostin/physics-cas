"""Check reproducibility and scope of Physics CAS extensions to the December work."""

import copy
import unittest

from research.december import audit, extend, source


class ExtensionTests(unittest.TestCase):
    def test_extension_both_sides(self):
        for key, p in extend.PROJECTS.items():
            with self.subTest(key=key):
                cfg = p.configuration()
                rows = p.sources()
                left, right = rows["challenge"], rows["solution"]
                self.assertEqual(left[p.spec], right[p.spec])
                self.assertIn(
                    ("theorem " + p.name + " : " + p.goal + " :=").encode(),
                    left[cfg["challenge_module"]],
                )
                prefix = "public import "
                for side, data in rows.items():
                    c = p.case.config
                    self.assertIn((prefix + c[side + "_module"]).encode(), data[p.theory])
                    self.assertEqual(list(data)[-1], cfg[side + "_module"])
                    for name in p.core:
                        name = "PhysicsCAS/" + name
                        self.assertEqual(left[name], right[name])
                for name in p.helpers:
                    self.assertNotIn(name, left)
                    self.assertIn(name, right)
                for data in right.values():
                    self.assertNotIn(b"sorry", data)
                self.assertEqual(cfg["permitted_axioms"], source.AXIOMS)
                self.assertNotEqual(cfg["theorem_names"], p.case.config["theorem_names"])

    def test_extension_reports(self):
        for key, p in extend.PROJECTS.items():
            with self.subTest(key=key):
                row = extend.audit_extension(key, audit.OUT)
                expected = extend.metadata(p, p.sources())
                for name in (
                    "source_revision",
                    "scope",
                    "theorem",
                    "verified",
                    "question_origin",
                    "question",
                    "extension_config_sha256",
                    "module_sha256",
                ):
                    with self.assertRaises(ValueError):
                        audit.validate(p.case, row | {name: "invalid"}, extension=expected)
                for side, modules in expected["module_sha256"].items():
                    for name in modules:
                        bad = copy.deepcopy(row)
                        bad["module_sha256"][side][name] = "f" * 64
                        with self.assertRaises(ValueError):
                            audit.validate(p.case, bad, extension=expected)
