"""Exact propagation, exclusions, time ordering and correlated errors."""

import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import transport
from physics_cas.transport_models import TIME, read
from physics_cas.transport_moments import (
    Node,
    analyze,
    chain,
    contrast,
    log_bounds,
    root_hi,
)
from research.transport_inputs import EXAMPLES, bao, orbits


def example():
    return {
        "parameters": ["u", "a", "b"],
        "flow": [["V", "u", "a+2*b*t"], ["X", "0", "V"]],
        "channels": {"speed": "V", "position": "X"},
        "data": [
            ["x", "position", "1", "3", "0"],
            ["v", "speed", "1", "4", "0"],
            ["v2", "speed", "2", "6", "0"],
        ],
        "tests": [["new", "position", "3", "?", "0"]],
    }


class TransportTests(unittest.TestCase):
    def test_propagation(self):
        s = example() | {"origin": "1/2"}
        p = read(s)
        v, x = p.states
        u, a, b = p.names
        self.assertEqual(p.states[x].subs(TIME, Q(1, 2)), 0)
        self.assertEqual(p.states[v].subs(TIME, Q(1, 2)), u)
        self.assertEqual(p.states[x].diff(TIME), p.states[v])
        self.assertEqual(p.states[v].diff(TIME), a + 2 * b * TIME)

    def test_nonautonomous(self):
        s = example()
        s["flow"][1][2] = "3*t^2*V+2*t*a"
        p = read(s)
        v, x = p.states
        self.assertEqual(
            sp.expand(p.states[x].diff(TIME) - 3 * TIME**2 * p.states[v] - 2 * TIME * p.names[1]), 0
        )
        self.assertIn("HasDerivAt", transport.certificate(transport.study(s)))

    def test_sparse_prediction(self):
        s = example()
        r = transport.study(s)
        (fitted,) = r["models"]
        self.assertEqual(fitted["terms"], ["u", "a"])
        self.assertEqual(fitted["training"]["point"], ["2", "2"])
        self.assertEqual(fitted["predictions"][0]["range"], ["15", "15"])
        after = transport.observe(r, ["new=16"])["models"][0]
        self.assertEqual(after["training"], fitted["training"])
        self.assertIn("conflict", after["joint"])
        with self.assertRaises(ValueError):
            transport.observe(r, ["new=15", "new=15"])

    def test_budget(self):
        r = transport.audit(transport.study(example() | {"budget": 1}))
        self.assertFalse(r["models"])
        self.assertTrue(r["diagnosis"]["unrestricted"])

    def test_multiple_equations(self):
        s = example()
        s["data"] = s["data"][:1]
        s["tests"] = [["new", "speed", "1", "?", "0"]]
        r = transport.audit(transport.study(s))
        self.assertEqual(len(r["models"]), 3)
        self.assertEqual(r["plan"]["selected"], "new")
        self.assertEqual({m["predictions"][0]["frozen"] for m in r["models"]}, {"3", "6", "9"})

    def test_relaxed_state(self):
        r = transport.audit(transport.study(orbits(broken=True)))
        d = r["diagnosis"]
        self.assertEqual(d["fields"], ["K"])
        self.assertEqual(len(d["contrast"]), 4)
        self.assertGreater(Q(d["center"]), Q(d["width"]))
        bad = deepcopy(r)
        bad["diagnosis"]["contrast"]["u1a"] = "0"
        with self.assertRaises(ValueError):
            transport.audit(bad)

    def test_conflicting_local_readings(self):
        s = example()
        s["data"].append(["second", "position", "1", "4", "0"])
        r = transport.audit(transport.study(s))
        self.assertEqual(r["diagnosis"]["fields"], [])
        self.assertEqual(set(r["diagnosis"]["contrast"]), {"x", "second"})

    def test_log_enclosure(self):
        with localcontext() as ctx:
            ctx.prec = 65
            for r in (Q(1), Q("1.001"), Q("1.934"), Q("3.33"), Q(100)):
                lo, hi = log_bounds(r)
                val = Q((Decimal(r.numerator) / Decimal(r.denominator)).ln())
                self.assertLessEqual(lo, val)
                self.assertLessEqual(val, hi)
                self.assertGreaterEqual(root_hi(r) ** 2, r)
                self.assertLess((root_hi(r) - Q(1, 10**18)) ** 2, r)

    def test_ellipse(self):
        for rho in (None, Q(0), Q("0.5"), Q("-0.5")):
            a = Node(Q(1), Q(1), Q(2), Q(3), Q(4), Q(4), rho)
            b = Node(Q(2), Q(1), Q(10), Q(3), Q(6), Q(4), rho)
            l = contrast(a, b, Q(0), "left", Q(1))
            h = contrast(a, b, Q(0), "right", Q(1))
            self.assertEqual(Q(l["center"][0]), 4)
            self.assertEqual(Q(h["center"][0]), -2)
            self.assertEqual(Q(l["uncertainty"]), 10 if rho is None else 3 + root_hi(25 + 24 * rho))
            self.assertEqual(Q(h["uncertainty"]), 10 if rho is None else 3 + root_hi(25 - 24 * rho))

    def test_order(self):
        edges = [
            {"direction": sign, "interval": [str(a), str(b)], "safe_below": str(w)}
            for a, b, sign, w in [
                (0, 2, 1, 4),
                (1, 3, -1, 30),
                (0, 1, 1, 5),
                (1, 2, -1, 6),
                (2, 3, 1, 9),
                (1, 3, 1, 40),
            ]
        ]
        self.assertEqual(chain(edges), [2, 3, 4])
        self.assertEqual(chain([]), [])

    def test_pair_control(self):
        s = bao()
        r = analyze(s, read(s))
        self.assertEqual([r["tests"][i]["direction"] for i in r["chain"]], [1, -1])
        self.assertEqual([t["direction"] for t in r["rate_only"]], [-1])
        self.assertEqual(len(r["positive_witness"]), 6)
        self.assertEqual(r["reversals"][0]["cap"], "547/25")
        s["moments"]["radius"] = "3"
        r = analyze(s, read(s))
        self.assertFalse(r["reversals"])
        self.assertFalse(any(t["direction"] == 1 for t in r["tests"]))

    def test_touch_is_not_direction(self):
        a = Node(Q(0), Q(1), Q(0), Q(0), None, Q(0), None)
        b = Node(Q(1), Q(1), Q(1), Q("0.5"), Q(2), Q("0.5"), None)
        self.assertEqual(contrast(a, b, Q(0), "right", Q(1))["direction"], 0)

    def test_audit(self):
        reports = [transport.study(s) for s in (example(), orbits(broken=True), bao(3))]
        with (
            patch("physics_cas.repair_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.repair_fit.fit", side_effect=AssertionError),
        ):
            for r in reports:
                self.assertEqual(transport.audit(r), r)
        reports[0]["models"][0]["predictions"][0]["proof"][0]["bound"] = "0"
        reports[1]["diagnosis"]["trials"][-1]["conflict"] = {}
        reports[2]["moments"]["reversals"][0]["cap"] = "123"
        for r in reports:
            with self.assertRaises(ValueError):
                transport.audit(r)

    def test_invalid(self):
        for update in (
            {"flow": [["V", "u", "V"], ["X", "0", "V"]]},
            {"flow": [["V", "u", "u*b"], ["X", "0", "V"]]},
            {"flow": [["V", "u", "1/t"], ["X", "0", "V"]]},
            {"flow": [["V", "u", "a"], ["X", "0", "V*t^17"]]},
            {"channels": {"position": "X*V", "speed": "V"}},
            {"channels": {"position": "X*(1-t)/(1-t)", "speed": "V"}},
            {"channels": {"position": "X", "speed": "1/u"}},
            {"moments": {"value": "speed", "rate": "position", "k": "1"}},
            {"parameters": ["t"]},
            {"budget": True},
            {"data": []},
        ):
            with self.assertRaises(ValueError, msg=update):
                transport.study(example() | update)
        s = bao()
        s["moments"]["rho"]["Dlrg1"] = "1"
        with self.assertRaises(ValueError):
            analyze(s, read(s))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            p = Path(tmp) / "test.json"
            q = Path(tmp) / "after.json"
            self.assertEqual(transport.main([str(EXAMPLES / "hidden.toml"), "--json", str(p)]), 0)
            self.assertEqual(transport.main(["--audit", str(p)]), 0)
            self.assertEqual(transport.main(["--replay", str(p)]), 0)
            self.assertEqual(
                transport.main(["--resume", str(p), "--read", "u3a=7351/160000", "--json", str(q)]),
                0,
            )
            self.assertEqual(json.loads(p.read_text())["input"]["tests"][0][3], "?")
            self.assertEqual(json.loads(q.read_text())["input"]["tests"][0][3], "7351/160000")
