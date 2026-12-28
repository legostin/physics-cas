"""Test frozen forecasts on later series, then eliminate calibration and drift separately."""

import hashlib
import json
from fractions import Fraction as Q

from . import holdout_rows, holdout_shape, lab
from .calibrate import display
from .holdout_rows import Problem
from .holdout_wave import check

FORMAT = "physics-cas/holdout/1"


def study(spec):
    p = Problem.load(spec)
    rules = {k: v for k, v in spec.items() if k != "series"}
    digest = hashlib.sha256(
        json.dumps(rules, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    result = {"format": FORMAT, "input": spec, "rules_sha256": digest, "status": "forecast"}
    if not p.series:
        return result
    records = {}
    for name, w in p.models.items():
        series = {}
        for label, rows in p.series.items():
            series[label] = {
                "full": holdout_rows.assess(w, p, rows),
                "shape": holdout_shape.assess(w, p, rows),
            }
        rejected = [key for key, item in series.items() if item["full"]["status"] == "refuted"]
        unresolved = [key for key, item in series.items() if item["full"]["status"] == "unresolved"]
        k = [max(Q(r["full"]["required"][i]) for r in series.values()) for i in (0, 1)]
        records[name] = {
            "series": series,
            "required": list(map(str, k)),
            "rejected": rejected,
            "status": "refuted" if rejected else "unresolved" if unresolved else "possible",
        }
    statuses = {v["status"] for v in records.values()}
    result["models"] = records
    result["status"] = (
        "possible"
        if "possible" in statuses
        else "unresolved"
        if "unresolved" in statuses
        else "refuted"
    )
    return result


def observe(parent, data):
    check(parent["status"] == "forecast" and isinstance(data, dict) and data.keys() == {"series"})
    return study(parent["input"] | data)


def audit(report):
    check(
        isinstance(report, dict) and report.get("format") == FORMAT and "input" in report,
        "Нужен отчёт holdout",
    )
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Отчёт holdout не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Правила", r["rules_sha256"])
    if "models" in r:
        p = str(Q(r["input"]["primary"]))
        for name, record in r["models"].items():
            print(name, "минимальный множитель", *map(display, record["required"]))
            for label, item in record["series"].items():
                shift = item["full"]["levels"][p]["calibration"]
                print(
                    " ",
                    label,
                    "полный",
                    item["full"]["status"],
                    "со сдвигом",
                    shift["status"],
                    "форма",
                    item["shape"]["status"],
                )
    print("Статус", r["status"])


def main(argv):
    from . import holdout_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "holdout",
        "Перенос фиксированных законов на новые измерения",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=holdout_lean,
    )
