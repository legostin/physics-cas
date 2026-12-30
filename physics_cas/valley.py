"""Find and obstruct polynomial potentials for a prescribed torus of global minima."""

import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q

from . import lab, twins
from .levels_models import number
from .radiative_orbits import candidates
from .valley_lattice import check, classify
from .valley_profiles import actions, chart, point_group, swaps
from .valley_well import evaluate, well

FORMAT = "physics-cas/valley/1"
SOURCE = {"scheme", "scale", "extra", "winding"}


def vector(x, d):
    check(isinstance(x, list) and len(x) == d)
    return tuple(map(number, x))


def design(w, r, flat, degree, velocity):
    result = classify(w, degree)
    model = well(result, r, flat, velocity)
    status = "built" if result["degree"] else "copies" if result["local_degree"] else "flat"
    return {"classification": result, "well": model, "status": status}


def orbit(s, degree, velocity):
    keys = {"mode", "waves", "radii_sq", "degree", "direction"}
    check(keys <= s.keys() <= keys | {"probe"})
    waves = s["waves"]
    d = len(velocity)
    check(isinstance(waves, list) and d <= len(waves) <= 9)
    check(
        all(
            isinstance(z, list)
            and len(z) == d
            and all(type(c) is int and abs(c) <= 64 for c in z)
            and any(z)
            for z in waves
        )
    )
    r = vector(s["radii_sq"], len(waves))
    check(all(t > 0 for t in r))
    out = design(tuple(map(tuple, waves)), r, 0, degree, velocity)
    if "probe" in s:
        p = s["probe"]
        check(isinstance(p, list) and len(p) == len(waves))
        out["probe"] = evaluate(out["well"], [vector(x, 2) for x in p], [])
    return out


def catalogue(s, degree, velocity):
    keys = SOURCE | {"mode", "degree", "direction"}
    check(keys <= s.keys() <= keys | {"pick"} and len(velocity) == 2)
    source = {k: s[k] for k in SOURCE}
    group, cap, winding, scale = twins.setup(source | {"depth": 0, "cut": 20})
    pick = s.get("pick")
    if "pick" in s:
        check(isinstance(pick, list) and len(pick) in (8, 9) and all(type(x) is int for x in pick))
    seen = {}
    forms = []
    samples = []
    counts = Counter()
    statuses = Counter()
    for info, blocks in candidates(group, cap, winding, pick):
        p = chart(blocks, scale)
        w = tuple(tuple(z["wave"]) for z in p["planes"])
        r = tuple(Q(z["radius_sq"]) for z in p["planes"])
        key = (w, r, p["complement"])
        if key not in seen:
            seen[key] = len(forms)
            forms.append(design(*key, degree, velocity))
        index = seen[key]
        samples.append(
            {
                "id": info["id"],
                "form": index,
                "chart": p,
                "swaps": swaps(p),
                "actions": actions(p, group),
            }
        )
        form = forms[index]
        counts[str(form["classification"]["degree"] or "open")] += 1
        statuses[form["status"]] += 1
    check(pick is None or len(samples) == 1, "Идентификатор отсутствует в каталоге")
    status = "empty" if not samples else next(iter(statuses)) if len(statuses) == 1 else "partial"
    return {
        "forms": forms,
        "samples": samples,
        "counts": dict(counts),
        "outcome": dict(statuses),
        "status": status,
        "symmetry": point_group(group),
    }


def study(s):
    check(
        isinstance(s, dict)
        and {"mode", "degree", "direction"} <= s.keys()
        and s["mode"] in ("orbit", "catalogue")
    )
    degree = s["degree"]
    check(type(degree) is int and 4 <= degree <= 16 and degree % 2 == 0)
    direction = s["direction"]
    check(isinstance(direction, list) and 1 <= len(direction) <= 6)
    velocity = vector(direction, len(direction))
    check(any(velocity))
    run = orbit if s["mode"] == "orbit" else catalogue
    return {"format": FORMAT, "input": deepcopy(s)} | deepcopy(run(s, degree, velocity))


def generate(z, extra):
    check(
        isinstance(z, dict)
        and isinstance(extra, dict)
        and {"degree", "direction"} <= extra.keys() <= {"degree", "direction", "pick"}
    )
    source = twins.audit(z)
    check("catalogue" in source and SOURCE <= source["input"].keys())
    out = study({"mode": "catalogue", **{k: source["input"][k] for k in SOURCE}, **extra})
    ids = [
        x["id"]
        for x in source["catalogue"]["samples"]
        if "pick" not in extra or x["id"] == extra["pick"]
    ]
    check([x["id"] for x in out["samples"]] == ids)
    return out


def observe(z, extra):
    check(
        isinstance(z, dict)
        and z.get("format") == FORMAT
        and isinstance(extra, dict)
        and extra
        and "mode" not in extra
    )
    return study(audit(z)["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Стабилизация", r["status"])
    if "forms" in r:
        print("Профилей", len(r["samples"]), "различных конструкций", len(r["forms"]))
        print("По степени", r["counts"], "по результату", r["outcome"])
    for t in r.get("forms", [r])[:5]:
        c = t["classification"]
        z = t["well"]
        print("Степень с зазором", c["local_degree"], "с единственной орбитой", c["degree"])
        print(
            "Нулевых мод",
            z["zero"],
            "массивных",
            z["massive"],
            "их спектр",
            z["spectrum"]["normal"],
        )
        print(
            "Компонент",
            c["steps"][-1]["components"],
            "начальное отклонение V/t⁴",
            z["curve"]["leading"],
        )
    if "probe" in r:
        print("Потенциал в контрольной точке", r["probe"]["total"])


def main(argv):
    from . import spectral_cli, valley_lean

    return spectral_cli.main(
        argv,
        "valley",
        "Синтезировать потенциал с заданным тором минимумов",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=valley_lean,
    )
