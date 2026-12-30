"""Search for equal quadratic responses and test the first observable difference."""

import json
from copy import deepcopy
from fractions import Fraction as Q

from . import exposure, lab, pendulum
from .casimir_shells import check, upper
from .evolve_model import root
from .levels_models import number
from .pendulum_model import prepare
from .shield_fourier import Group
from .twins_motion import compare
from .twins_orbits import match
from .twins_sign import quotient

FORMAT = "physics-cas/twins/1"


def setup(spec):
    check(isinstance(spec, dict) and {"cut", "depth"} <= spec.keys())
    extra = spec.keys() - {"cut", "depth"}
    if extra in ({"dimension", "sides", "delta"}, {"dimension", "sides", "delta", "extreme"}):
        return None
    if extra == {"source", "days"}:
        tr = spec["source"]
        check(isinstance(tr, dict))
        trial = prepare(tr)
        check(spec["days"] == "full" or 0 < number(spec["days"]) <= trial.horizon)
        source = tr["source"]["source"]
        g = Group.parse(source["source"]["scheme"])
        cap, winding = source["extra"], source["winding"]
        lam = trial.scale.hi
    else:
        check(extra == {"scheme", "extra", "winding", "scale"})
        g = Group.parse(spec["scheme"])
        lam = number(spec["scale"])
        cap, winding = spec["extra"], spec["winding"]
    check(g.record() in ([10, 1, 4], [10, 1, 6], [5, 2, 2], [5, 2, 3]) and 0 < lam <= Q(1, 200))
    check(type(cap) is int and 5 <= cap <= 12 and type(winding) is int and 1 <= winding <= 4)
    return g, cap, winding, lam


def trajectory(z, s, cut, depth):
    source = s["source"]
    sample = z["samples"]
    hit = next(
        (a for a in z["twins"] if source["pick"] in [sample[i]["id"] for i in a["pair"]]), None
    )
    if not hit or not hit["degree"]:
        return {"status": "open", "by": "partner"}
    i, j = hit["pair"]
    if sample[i]["rings"]["axis"]:
        return {"status": "open", "by": "axis"}
    ids = [sample[i]["id"], sample[j]["id"]]
    choices = {tuple(v["id"]) for v in exposure.setup(source["source"])[0]}
    if not all(tuple(key) in choices for key in ids):
        return {"status": "open", "by": "selection"}
    return compare(source, ids, s["days"], depth, cut)


def study(s):
    data = setup(s)
    cut, depth = s["cut"], s["depth"]
    out = {"format": FORMAT, "input": deepcopy(s)}
    if data is None:
        q = quotient(
            s["dimension"],
            s["sides"],
            number(s["delta"]),
            cut,
            depth,
            extreme=s.get("extreme", True),
        )
        return out | {"law": q, "status": "signed" if q["sign"] else "open"}
    g, cap, winding, lam = data
    check(type(cut) is int and 20 <= cut <= 192)
    check(type(depth) is int and 0 <= depth < 5)
    z = match(g, cap, winding)
    delta = upper(max(2 * lam**2, lam * root(Q(1, 5)).hi))
    law = quotient(20, 5, delta, cut, depth)
    status = (
        "empty"
        if not z["samples"]
        else "unique"
        if not z["twins"]
        else "resolved"
        if law["sign"] and all(v["degree"] for v in z["twins"])
        else "open"
    )
    out |= {
        "scheme": g.record(),
        "scale": str(lam),
        "catalogue": z,
        "law": law,
        "catalogue_status": status,
    }
    if "source" in s:
        motion = trajectory(z, s, cut, depth)
        out["motion"] = motion
        status = motion["status"]
    return out | {"status": status}


def generate(z, extra):
    check(z.get("format") == pendulum.FORMAT and isinstance(extra, dict) and "source" not in extra)
    return study(extra | {"source": z["input"]})


def observe(z, extra):
    check(z.get("format") == FORMAT and isinstance(extra, dict) and extra and "source" not in extra)
    return study(z["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Линейные совпадения", r["status"])
    if "catalogue" in r:
        z = r["catalogue"]
        print("Геометрий", len(z["samples"]), "классов", z["classes"], "пар", len(z["twins"]))
    print("Знак после деления", r["law"]["sign"])
    if (w := r.get("motion")) is not None:
        if w["status"] == "bounded":
            print("Граница разности сигналов", w["signal_max"], "в единицах 10⁻¹⁸")
        else:
            print("Причина", w.get("by", "сравнение траекторий"))


def main(argv):
    from . import spectral_cli, twins_lean

    return spectral_cli.main(
        argv,
        "twins",
        "Найти неразличимые линейные спектры и первый различающий сигнал",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=twins_lean,
    )
