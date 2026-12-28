"""Conditional test of the visible unit momentum as an electron mass."""

from fractions import Fraction as Q
from math import ceil

from physics_cas.campaign_lean import Certificates
from physics_cas.casimir_lean import facts
from physics_cas.casimir_shells import check
from physics_cas.evolve_lean import rat
from physics_cas.evolve_model import root

from .evolve_inputs import NAMES, request

CAP = Q("12.1")
MAX = Q("0.005")


def select(t):
    # For either residual sign take the strongest necessary bound, then
    # relax it uniformly to CAP*lambda^(5/4).
    u = t["upper"]
    row = next((v for v in t["necessary"] if v["upper"] == u), None)
    d = row if row else t["clock_cap"]
    f = Q(d["factor"][1] if row else d["factor"])
    j = d["delta"]
    check(j >= 5 and f**4 * MAX ** (j - 5) < CAP**4)
    return {"power": j, "factor": str(f), "from": "curvature" if row else "clock"}


def test_momentum(classes, results):
    check(len(classes) == 64)
    rows = {}
    for k in NAMES:
        s = request(k)["sector"]
        case = "allflip0" if s["D"] > 0 else "allscan0"
        p = results[case]
        parent = p["input"]["source"]
        a, b = map(Q, p["input"]["sector"]["coupling"])
        check(parent["scheme"] == s["scheme"] and a <= s["D"] <= b)
        y = Q(s["scale"])
        h = s["height_ev"]
        check(0 < y <= MAX and h > 0)
        limit = ceil(root(root((CAP * h) ** 4 * y**5).hi).hi)
        check(limit < 32000)
        rows[k] = {"origin": case, "height_ev": h, "scale": str(y), "upper_ev": limit}
    return {
        "conditions": classes,
        "coefficient": str(CAP),
        "limit": str(MAX),
        "trials": rows,
        "electron": {
            "reference": "CODATA 2022",
            "source": "https://physics.nist.gov/cuu/Constants/Table/allascii.txt",
            "energy_mev": "0.51099895069",
            "standard_uncertainty_mev": "0.00000000016",
        },
    }


def certificate(data):
    p = Certificates()
    u = rat(data["coefficient"])
    x = rat(data["limit"])
    for _, v in sorted(data["conditions"].items()):
        f = rat(v["factor"])
        j = v["power"]
        facts(p, [f"5 ≤ ({j}:ℕ)", f"{f}^4*{x}^{j - 5} < {u}^4"])
    for _, v in sorted(data["trials"].items()):
        s, h, b = rat(v["scale"]), v["height_ev"], v["upper_ev"]
        facts(p, [f"0 < {s}", f"{s} ≤ {x}", f"({u}*{h})^4*{s}^5 ≤ {b}^4", f"({b}:ℚ) < 32000"])
    a = data["electron"]
    facts(
        p,
        [f"32000 < 1000000*({rat(Q(a['energy_mev']))}-10*{rat(Q(a['standard_uncertainty_mev']))})"],
    )
    return (
        "-- Conditional mass comparisons. CODATA and the spectral bounds are input data.\n"
        "import PhysicsCAS.Casimir\n" + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
    )
