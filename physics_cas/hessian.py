"""Classify Hessian freedom of a whole orbit and test a fixed two-field model."""

import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q

from . import exposure, lab, pendulum, vacuum
from .casimir_shells import check
from .hessian_rank import classify
from .hessian_spectrum import at_point, envelope, projection
from .levels_models import number
from .polygon_orbit import identify
from .radiative import interval
from .radiative_orbits import candidates
from .shield_fourier import Group

FORMAT = "physics-cas/hessian/1"


def setup(s):
    keys = {"source", "model", "symmetry", "scale", "matter_ev", "period"}
    check(
        isinstance(s, dict)
        and keys <= s.keys() <= keys | {"pick"}
        and isinstance(s["source"], dict)
    )
    check(s["model"] in ("exposure", "pendulum") and s["symmetry"] in ("all", "blocks"))
    tr = s["source"] if s["model"] == "pendulum" else None
    base = tr.get("source") if tr is not None else s["source"]
    rows, t, _, _ = exposure.setup(base)
    rc = base["source"]
    g = Group.parse(rc["source"]["scheme"])
    form = identify(g)
    check(g.order == 10 and form, "Нужны два пятиугольника")
    sign = 1 if form["swap"] else -1
    D = interval(vacuum.study(rc["source"]["source"])["coupling"])
    d = D.scale(sign)
    check(5 <= d.lo <= d.hi <= 7, "Нужен канонический интервал 5 ≤ d ≤ 7")
    check(tr is None or "pick" not in s)
    if tr is not None or "pick" in s:
        pick = (tr if tr is not None else s).get("pick")
        check(isinstance(pick, list) and all(type(v) is int for v in pick))
        rows = [r for r in rows if r["id"] == pick]
        check(len(rows) == 1)
    L, H, T = (number(s[k]) for k in ("scale", "matter_ev", "period"))
    check(max(t.scale.lo, Q("1e-16")) <= L <= t.scale.hi and 0 <= H <= number(base["matter_ev"]))
    check((H == 0 or H >= Q("1e-12")) and Q("1e-12") <= T <= 10**20)
    G = number(base["gravity"])
    check(Q("1e-20") <= G <= 1)
    law = envelope(G, t.scale.hi, d)
    point = at_point(law, L, H, T)
    return g, sign, D, rc, rows, tr, t.scale.hi, law, point


def study(s):
    g, sign, D, rc, rows, tr, high, law, point = setup(s)
    group = s["symmetry"] == "all"
    output = []
    window = None
    choices = {
        tuple(z["id"]): b for z, b in candidates(g, rc["extra"], rc["winding"], rc.get("pick"))
    }
    for item in rows:
        blocks = choices[tuple(item["id"])]
        check([b.record() for b in blocks] == item["blocks"])
        q = classify(blocks, high)
        eigen = q["rank"] if group else q["block_rank"]
        keep = q["protected"] if group else q["independent"]
        label = "fixed" if keep else "free" if eigen == 3 else "partial"
        output.append({"id": item["id"], "dimension": item["dimension"], "label": label} | q)
        if tr is not None and keep:
            window = projection(tr, blocks, D, sign)
    counts = Counter(v["label"] for v in output)
    status = output[0]["label"] if len(counts) == 1 else "mixed"
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "scheme": g.record(),
        "height": str(high),
        "sign": sign,
        "law": law,
        "example": point if counts["fixed"] else None,
        "rows": output,
        "counts": dict(counts),
        "window": window,
        "status": status,
    }


def generate(z, extra):
    model = {exposure.FORMAT: "exposure", pendulum.FORMAT: "pendulum"}.get(z.get("format"))
    check(model and isinstance(extra, dict) and not {"source", "model"}.intersection(extra))
    return study(extra | {"source": z["input"], "model": model})


def observe(z, extra):
    check(
        z.get("format") == FORMAT
        and isinstance(extra, dict)
        and extra
        and not {"source", "model"}.intersection(extra)
    )
    return study(z["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Свобода матрицы масс", r["counts"])
    if r["counts"].get("fixed"):
        print(
            "При защите знак для H>0", r["sign"], "нижний коэффициент", r["law"]["coefficient"][0]
        )
        print("В примере исключены два периода не короче порога", r["example"]["excluded"])
    if (z := r["window"]) is not None:
        print("Исходная модель", z["status"], "граница |sin 2θ|", z.get("sin2_max"))


def main(argv):
    from . import hessian_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "hessian",
        "Найти все допустимые матрицы масс и границы смешивания",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=hessian_lean,
    )
