"""Re-evaluate the force bound of 087 with extended matter uncertainties."""

from fractions import Fraction as Q

from physics_cas import saddle, virial
from physics_cas.assay_data import check, compile_model, component
from physics_cas.contrast import dot
from physics_cas.levels_models import difference
from physics_cas.mixing_bounds import rows

from .anchor_controls import coefficients
from .assay_inputs import ROOT, binding, mix
from .budget_inputs import RESPONSE
from .orbit_inputs import MAIN


def earth():
    terms = {k: binding(*atom) for k, atom in MAIN.items()}
    quartz = mix([(Q(MAIN[k][2]) * n, terms[k]) for k, n in (("Si", 1), ("O", 2))])
    return mix([(45, quartz), (32, terms["Fe"]), (14, terms["Mg"])])


def charges(model):
    e = list(earth().values())
    q0, a, m0, h = list(coefficients())[2]
    out = []
    for c in model.corners:
        x = c.point[0]
        q = q0 + dot(e, c.point[1:])
        m = c.base + x * h
        if not any(c.point[1:]):
            check(m == m0)
        out.append((q, a, m, h))
    return sorted(set(out))


def force(source, report, rounded):
    z = source
    model = compile_model(report["input"])
    p = z["common"]["potential"]
    D = Q(p["D"])
    check(Q(p["response"]) == RESPONSE)
    matter = charges(model)
    _, sign, ends = virial.charges(
        {"D": [str(D)] * 2, "charges": [list(map(str, t)) for t in matter]}
    )
    check(sign == z["direction"])
    w = z["witness"]
    t = rows(z["input"]["data"])
    check(z["input"]["exposure"] == "same")
    plan = virial.search(t, w["bounds"], sign, ends, "same", None)
    first = plan["strongest"][0]
    check(first["rows"] == [0, 1, 2] and first["sign"] == sign)
    ref = Q(first["minimum"])
    gain = ref * abs(D) / Q(ends[0]["delta"])
    check(all(c.point[0] == Q(c.direction, 5) for c in model.corners))
    selected = [c for c in model.corners if c.point[0] * D == 1]
    check(ref == gain * min(c.base for c in selected))
    cases = dict(report["designs"])
    cases["d1000"] = next(r for r in rounded["rounded"] if r["parts"] == 1000)
    signals = {}
    for k, design in cases.items():
        if k == "gap":
            continue
        if k == "d1000":
            net = difference(*(component(model.names, design["pair"][i]) for i in ("A", "B")))
        else:
            net = [Q(design["weights"].get(i, 0)) for i in model.names]
        lo = min(c.direction * dot(net, c.values) for c in selected)
        check(lo > 0)
        signals[k] = str(lo * gain)
    cap = Q(0)
    qmax = max(abs(q * D - a) for q, a, _, _ in matter)
    dmax = max(abs(d * D - h) for _, _, d, h in matter)
    for label in w["charts"]:
        x, y = map(Q, z["trials"][label]["guard"]["tube"])
        cap = max(cap, Q("10.2") * dmax * (1 + qmax) * (x * x + y * y) / RESPONSE)
    check(cap < 8350)
    return {
        "D": str(D),
        "rows": first["rows"],
        "charts": w["charts"],
        "reference_signs": w["signs"],
        "mixture_signs": [s * sign for s in w["signs"]],
        "reference_min": str(ref),
        "gain": str(gain),
        "minimum": signals,
        "filter": str(cap),
    }


def transfer(reports):
    fixed = compile_model(reports["fixed"]["input"])
    check(charges(fixed) == list(coefficients())[::4])
    out = {}
    for name in ("highMinus", "highPlus"):
        source = saddle.replay(ROOT / f"reports/saddle/{name}.json")
        out[name] = {}
        for fixed, broad in [("fixed", "coulomb"), ("fixedWide", "wide")]:
            d = force(source, reports[fixed], reports[broad])
            if fixed == "fixed":
                check(d["reference_min"] == source["witness"]["plan"]["strongest"][0]["minimum"])
            out[name][fixed] = d
    return out
