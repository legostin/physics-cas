"""Generate periodic interactions and test cancellation of common vacuum terms."""

import json

from . import lab
from .shield_fourier import analyze, curvature
from .shield_mass import direction, screen
from .shield_modes import build, check

FORMAT = "physics-cas/shield/1"


def study(spec):
    check(
        isinstance(spec, dict)
        and {"degree"}
        <= spec.keys()
        <= {
            "degree",
            "geometry",
            "profile",
            "hessians",
            "radius",
            "modes",
            "budget",
            "scheme",
            "changes",
            "probe",
        }
    )
    modes, response = build(spec)
    if "changes" in spec and isinstance(spec["changes"], dict) and "common" in spec["changes"]:
        check(spec["changes"].keys() == {"common"})
        name = spec["changes"]["common"]
        check(isinstance(name, str) and name in response["coefficients"])
        z = analyze({k: v for k, v in spec.items() if k != "changes"}, modes)
        check(z["status"] == "cancelled")
        witness = shared(response, name)
        z.update(status="exposed", through=0, sharp=False, first=witness)
        z.pop("leading", None)
    else:
        z = analyze(spec, modes)
    if "first" in z and "changes" not in spec:
        z["curvatures"] = curvature(modes, response["frame"], z["first"], z["leading"])
    result = {
        "format": FORMAT,
        "input": spec,
        "response": response,
        "test": z,
        "status": z["status"],
    }
    if "curvatures" in z:
        result["mass"] = direction(z["curvatures"])
    if "probe" in spec:
        check("mass" in result and "profile" in response)
        result["clock"] = screen(result["mass"], spec["probe"], response["profile"])
    return result


def shared(response, name):
    """One channel remains the same function of the fields in every copy."""
    from fractions import Fraction as Q

    row = [Q(x) for x in response["coefficients"][name]]
    check(any(row))
    i = next(j for j, x in enumerate(row) if x)
    h = str(-row[i] / 2)
    return {
        "order": 1,
        "harmonic": response["harmonics"][i],
        "channel": name,
        "per_copy": h,
        "root_order": 1,
        "mean_coefficient": [h],
    }


def observe(parent, extra):
    check(parent["status"] in ("cancelled", "exposed") and "changes" not in parent["input"])
    check(isinstance(extra, dict) and extra.keys() == {"changes"})
    return study({k: v for k, v in parent["input"].items() if k != "probe"} | extra)


def generate(parent, request):
    from . import mixing, predict, reciprocity

    check(isinstance(request, dict) and "profile" in request and "geometry" not in request)
    check(parent["format"] in (predict.FORMAT, mixing.FORMAT, reciprocity.FORMAT))
    x = parent["input"]
    if parent["format"] == predict.FORMAT:
        x = x["source"]
    check("geometry" in x, "Родительская модель не задаёт геометрию взаимодействий")
    if "probe" in request:
        p = request["probe"]
        check(
            parent["format"] != reciprocity.FORMAT and isinstance(p, dict) and p.keys() <= {"ratio"}
        )
        probe = {
            "data": x["data"],
            "turn": x["turn"],
            "gain": x["law"]["gain"],
            "fraction": x["law"]["fraction"],
        }
        request = request | {"probe": probe | p}
    return study({"geometry": x["geometry"]} | request)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не воспроизводится симметрия копий")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    r = report["test"]
    print("Видимые направления", report["response"]["modes"])
    if "clock" in report:
        print(
            "Если массы задаёт только первый оставшийся член, проверка по часам",
            report["clock"]["status"],
        )
    print("Для степени", r["degree"], "нужно как минимум копий", r["minimum_at_least"])
    if r["status"] == "insufficient":
        print("Указанного числа копий недостаточно при любых положительных весах")
    elif r["status"] == "unresolved":
        print("Группа сдвигов в пределах бюджета не найдена")
    else:
        print("Копий", r["copies"], "сокращение проверено до степени", r["through"])
        if "first" in r:
            z = r["first"]
            print("Первая несокращённая гармоника", z["harmonic"], "степень", z["order"])


def main(argv):
    from . import shield_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "shield",
        "Периодические взаимодействия и подавление вакуумных членов",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=shield_lean,
    )
