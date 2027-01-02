"""Cross-check the obstruction matrix against direct differentiation."""

import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

from physics_cas import commands, lab, separate, separate_lean, workflow
from physics_cas.separate_map import compile_map
from research.duo_checks import OBSERVATIONS, archived
from research.duo_inputs import (
    BOOST,
    CASES,
    EX,
    FLOW,
    LIGHT,
    OUT,
    RATIO,
    SOURCE,
    load,
    recipe,
)


def model(name):
    prev, data, _ = CASES[name]
    return model(prev) | data if prev else data


def directions(c):
    z, t = c.axes
    p, q = c.p.value(), c.q.value()
    inverse = sp.Matrix([p, q]).jacobian(c.axes).inv()

    def partial(expr, index):
        return sp.cancel(expr.diff(z) * inverse[0, index] + expr.diff(t) * inverse[1, index])

    return partial


class Separate(unittest.TestCase):
    def test_ordinary_and_logarithmic(self):
        for key in (
            "ratio",
            "source",
            "ordinary",
            "doppler",
            "mixed",
            "discover",
            "masked",
            "constant",
            "cancel",
            "quadratic",
        ):
            with self.subTest(key=key):
                c = compile_map(model(key))
                diff = directions(c)
                for index, term in enumerate(c.terms):
                    y = term.expr.value()
                    first = sp.cancel(diff(y, 0) / (y if term.mode == "logarithmic" else 1))
                    self.assertEqual(sp.cancel(first - term.slope.value()), 0)
                    second = diff(first, 1)
                    scaled = c.columns[index] * c.q.den**2 / (c.denominator * c.jac)
                    self.assertEqual(sp.cancel(second - scaled), 0)
                    z, t = c.axes
                    rebuilt = sum(row[index] * z**i * t**j for (i, j), row in c.rows.items())
                    self.assertEqual(sp.expand(rebuilt - c.columns[index]), 0)

    def test_universal_vs_special(self):
        data = LIGHT | {"parameters": ["k"], "additive": {"a": "s^2", "b": "k*t^2"}}
        r = separate.study(data)
        self.assertEqual(r["status"], "conditional")
        self.assertEqual(r["laws"], [])
        self.assertEqual(r["candidates"][0]["individual"]["kind"], "never")
        self.assertEqual(r["candidates"][1]["individual"], {"kind": "iff", "necessary_zero": ["k"]})
        for a in range(-3, 4):
            s = separate.observe(r, {"fix": {"k": a}})
            self.assertEqual(s["status"], "found")
            u, v = map(int, s["laws"][0])
            self.assertEqual(u, a * v)
            self.assertEqual(len(s["laws"]), 1)
        joint = separate.study(LIGHT | {"parameters": ["k", "l"], "additive": {"a": "s^2*(k-l)"}})
        self.assertEqual(joint["candidates"][0]["individual"]["kind"], "partial")
        self.assertEqual(separate.observe(joint, {"fix": {"k": -1, "l": -1}})["status"], "found")

    def test_chart_change(self):
        # u=z/(1+t), v=t, w=z. Then w=u+uv has mixed derivative one.
        data = {
            "latent": ["z", "t"],
            "profiles": ["z/(1+t)", "t"],
            "additive": {"w": "z", "v": "t", "u": "z/(1+t)"},
        }
        r = separate.study(data)
        self.assertEqual([t["mixed"] for t in r["candidates"]], ["0", "0", "1"])
        self.assertEqual([a["kind"] for a in r["dependence"]], ["first", "second"])
        self.assertEqual(separate.study(model("constant"))["dependence"][0]["kind"], "constant")
        self.assertEqual(separate.study(model("masked"))["dependence"][0]["kind"], "both")
        # A logarithmic observation may be well-defined without adjoining any logarithm.
        self.assertEqual(separate.study(model("ordinary"))["status"], "excluded")
        self.assertEqual(len(separate.study(model("doppler"))["laws"]), 2)

    def test_degree_three_and_ranks(self):
        for j in range(1, 4):
            for data in (LIGHT, BOOST):
                c = compile_map(data | {"degree": j})
                r = separate.study(data | {"degree": j})
                mat = sp.Matrix(list(c.rows.values())) if c.rows else sp.zeros(0, len(c.inputs))
                family = sp.Matrix([[int(i) for i in v] for v in r["laws"]])
                if r["laws"]:
                    self.assertEqual(family.rank(), family.rows)
                    self.assertTrue((mat * family.T).is_zero_matrix)
                self.assertEqual(len(c.terms) - mat.rank(), len(r["laws"]))
                if data is LIGHT:
                    self.assertEqual(len(r["laws"]), 2 * j)

    def test_conditional_classification(self):
        for data, names in ((RATIO, ["k", "l"]), (SOURCE, ["m"])):
            r = separate.study(data)
            self.assertEqual(
                r["candidates"][0]["individual"], {"kind": "iff", "necessary_zero": names}
            )
            self.assertEqual(
                separate.observe(r, {"fix": dict.fromkeys(names, 0)})["status"], "found"
            )
        p, q, m = sp.symbols("p q m")
        t = (p + q - 2 * m) / (p * q - m**2)
        self.assertEqual(
            sp.cancel(t.diff(p, q) + 2 * m * (p - m) * (q - m) / (p * q - m**2) ** 3), 0
        )

    def test_singular_and_cancellations(self):
        r = separate.study(model("singular"))
        self.assertEqual(r["status"], "singular")
        self.assertIn("exact chart.jac", separate_lean.certificate(r))
        # The input guard must survive symbolic cancellation and specialization.
        d = LIGHT | {"parameters": ["k"], "logarithmic": {"f": "s*k/k"}}
        self.assertIn("k", separate.study(d)["nonzero"])
        with self.assertRaises(ValueError):
            separate.study(d | {"fix": {"k": 0}})
        r = separate.study(model("cancel"))
        self.assertTrue(any("z" in k and "t" in k for k in r["nonzero"]))
        self.assertEqual(r["dependence"][0]["kind"], "first")

    def test_invalid(self):
        for extra in (
            {"latent": ["x"]},
            {"latent": ["p", "p"]},
            {"latent": ["1", "t"]},
            {"parameters": ["p"]},
            {"parameters": list("abcdefghi")},
            {"profiles": ["p"]},
            {"profiles": ["p", "unknown"]},
            {"profiles": ["p", "1/(q-q)"]},
            {"additive": {}},
            {"additive": {"a": 1}},
            {"logarithmic": {"a": "0"}},
            {"logarithmic": {"second": "p"}},
            {"logarithmic": {"a": "__import__('os')"}},
            {"fix": {"who": 1}},
            {"fix": {"m": True}},
            {"fix": {"m": 0.5}},
            {"fix": {"m": "1/0"}},
            {"degree": False},
            {"degree": 4},
            {"degree": 0},
            {"other": "x"},
            {"degree": 3, "additive": dict.fromkeys(list("abcd"), "p")},
        ):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                separate.study(SOURCE | extra)
        with self.assertRaises(ValueError):
            separate.observe(separate.study(LIGHT | {"degree": 1}), {"profiles": ["s", "t"]})

    def test_forgery(self):
        r = separate.study(SOURCE)
        for key, v in (
            ("format", "old"),
            ("extra", []),
            ("status", "found"),
            ("input", {}),
            ("laws", [["1"]]),
            ("jacobian_numerator", "0"),
            ("response_factor", "2"),
            ("matrix", []),
            ("denominator", "0"),
            ("nonzero", []),
            ("candidates", []),
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                separate.audit(r | {key: v})
        r["candidates"][0]["individual"]["necessary_zero"] = []
        with self.assertRaises(ValueError):
            separate_lean.certificate(r)


class Archive(unittest.TestCase):
    def test_registry(self):
        self.assertEqual(commands.engine("separate"), separate)
        self.assertEqual(commands.FORMATS[separate.FORMAT], "separate")
        self.assertEqual(FLOW.read_text(), recipe())
        self.assertEqual(workflow.replay(OUT.parent / "workflow/separate.json"), workflow.run(FLOW))

    def test_examples(self):
        for name, (_, data, status) in CASES.items():
            with self.subTest(name=name):
                self.assertEqual(data, load(name))
                r = separate.study(model(name))
                self.assertEqual(r["status"], status)
                path = OUT / f"{name}.json"
                self.assertEqual(path.read_text(), lab.encode(r))
                self.assertEqual(separate.replay(path), r)
                self.assertEqual((EX / f"{name}.lean").read_text(), separate_lean.certificate(r))

    def test_kernel(self):
        for key in OBSERVATIONS:
            row = json.loads((OUT / (key + ".json")).read_text())
            archived(key, row)
            with self.assertRaises(ValueError):
                archived(key, row | {"sources": {}})
            with self.assertRaises(ValueError):
                archived(key, row | {"verified": ["NANODA_STDIN_ACCEPTED"]})

    def test_cli(self):
        with (
            TemporaryDirectory() as folder,
            redirect_stdout(StringIO()) as out,
            redirect_stderr(StringIO()),
        ):
            report = str(Path(folder) / "source.json")
            lean = str(Path(folder) / "free.lean")
            self.assertEqual(separate.main([str(EX / "source.toml"), "--json", report]), 0)
            self.assertEqual(separate.main(["--audit", report]), 0)
            self.assertEqual(
                separate.main(
                    ["--resume", report, "--read", str(EX / "free.toml"), "--emit", lean]
                ),
                0,
            )
            self.assertEqual(Path(lean).read_bytes(), (EX / "free.lean").read_bytes())
            self.assertEqual(separate.main(["--replay", report]), 0)
            self.assertIn("REPRODUCED", out.getvalue())
            self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
            Path(report).write_text("{}")
            self.assertEqual(separate.main(["--audit", report]), 1)
