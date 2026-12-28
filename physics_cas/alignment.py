"""Discover identities between harmonic observables, then predict or test a line."""

import json
from functools import lru_cache

from . import alignment_geometry, lab
from .alignment_spectrum import analyze, frequencies
from .calibrate import display
from .spectral_relations import check, search

FORMAT = "physics-cas/alignment/1"


def hypothesis(extra=False, degree=4):
    return {
        "latent": ["p", "q", "h", "k", "t", "g"] + (["w"] if extra else []),
        "outputs": {
            "Xa": "h*p^2",
            "Xb": "-h*q^2",
            "Xc": "2*k*p*q",
            "Ya": "(t+g*h)*p^2",
            "Yb": "(t-g*h)*q^2",
            "Yc": "2*(g*k+w)*p*q" if extra else "2*g*k*p*q",
        },
        "degree": degree,
    }


@lru_cache(maxsize=4)
def library(degree):
    results = {
        k: search(hypothesis(t, degree)) for k, t in (("aligned", False), ("perturbed", True))
    }
    return lab.encode(results)


def study(spec):
    check(isinstance(spec, dict))
    base = {"format": FORMAT, "input": spec, "status": "forecast"}
    if "outputs" in spec:
        return base | {"mode": "polynomial", "relations": search(spec)}
    check(
        {"frequencies"}
        <= spec.keys()
        <= {"frequencies", "resolution", "degree", "geometry", "pair", "slots", "readings"}
    )
    check(("geometry" in spec) == ("pair" in spec) and ("slots" not in spec or "geometry" in spec))
    degree = spec.get("degree", 4)
    check(type(degree) is int and 3 <= degree <= 4)
    results = json.loads(library(degree))
    (eq,) = results["aligned"][2]["new"]
    layout = frequencies(spec["frequencies"], spec.get("resolution", 0))
    view = analyze(spec.get("readings", {}), layout, eq)
    report = base | {
        "mode": "spectral",
        "hypothesis": "commuting",
        "library": results,
        "layout": layout,
        "observation": view,
        "status": view["status"],
    }
    if "geometry" in spec:
        report["catalogue"] = alignment_geometry.catalogue(
            spec["geometry"], spec["pair"], spec.get("slots", 0)
        )
    return report


def observe(parent, extra):
    check(
        parent["status"] == "forecast"
        and parent["mode"] == "spectral"
        and isinstance(extra, dict)
        and extra.keys() == {"readings"}
        and isinstance(extra["readings"], dict)
        and extra["readings"]
    )
    original = parent["input"]
    known = original.get("readings", {})
    check(not (known.keys() & extra["readings"].keys()), "Нельзя заменять уже открытые линии")
    return study(original | {"readings": known | extra["readings"]})


def generate(parent, extra):
    from . import anchor, hierarchy, reciprocity

    check(isinstance(extra, dict) and "geometry" not in extra)
    s = parent["input"]
    check("geometry" in s)
    if parent["format"] == anchor.FORMAT:
        check(not {"pair", "slots"} & extra.keys())
        extra = extra | {"pair": s["pair"], "slots": s.get("dormant", 0)}
    else:
        check(parent["format"] in (reciprocity.FORMAT, hierarchy.FORMAT))
    # Carry over the geometry only. No clock or satellite rows are spectral detections.
    return study(extra | {"geometry": s["geometry"]})


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    rebuilt = study(report["input"])
    check(
        lab.encode(report) == lab.encode(rebuilt), "Проверка спектральных связей не воспроизводится"
    )
    return rebuilt


def replay(path):
    return audit(json.loads(path.read_text()))


def render(law):
    pieces = []
    for c, keys in law:
        sign = " − " if c < 0 else " + "
        factors = ([] if abs(c) == 1 and keys else [str(abs(c))]) + keys
        pieces.append((sign if pieces else ("−" if c < 0 else "")) + "·".join(factors))
    return "".join(pieces) + " = 0"


def disk(v):
    a, b, t = map(display, v)
    return f"({a}, {b})   радиус {t}"


def summary(report):
    mode = report["mode"]
    tables = report["library"] if mode == "spectral" else {"relations": report["relations"]}
    for name, levels in tables.items():
        for level in levels:
            for law in level["new"]:
                print(name, render(law))
        if not any(v["new"] for v in levels):
            print(name, "тождеств до степени", levels[-1]["degree"], "нет")
    if mode == "spectral":
        obs = report["observation"]
        if "prediction" in obs:
            for key, val in obs["prediction"].items():
                print("Прогноз", key, disk(val))
        if "residual" in obs:
            print("Невязка", disk(obs["residual"]))
        if "phase_failure" in obs:
            print("Нарушены условия на фазы", ", ".join(sorted(obs["phase_failure"])))
        if "realization" in obs:
            print(
                "Найдена реализация, квадрат параметра смешивания",
                obs["realization"]["mixing_squared"],
            )
        if "reason" in obs:
            print(obs["reason"])
        for key, p in report.get("catalogue", {}).get("profiles", {}).items():
            print(key, "нулевые корреляции", p["balanced"])
            if p.get("joint"):
                print("Совместная граница", display(p["joint"]["lower"]))
        print("Гипотеза о коммутирующих откликах", report["status"])


def main(argv):
    from . import alignment_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "alignment",
        "Поиск связей гармонических амплитуд",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=alignment_lean,
    )
