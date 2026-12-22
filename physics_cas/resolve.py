"""Which violations could still look exactly like the null hypothesis?"""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from pathlib import Path

from . import lab
from .lean import verify
from .resolve_lean import LEMMAS, certificate
from .resolve_metric import transfer
from .resolve_models import check
from .resolve_search import audit, run
from .synthesis_lean import THEOREM


def study(spec):
    return run(spec)


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"])
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def observe(report, measurements):
    spec = deepcopy(report["input"])
    pending = {row[0]: row for row in spec.get("probes", [])}
    budget = spec.get("budget", 1)
    for item in measurements:
        key, sep, value = item.partition("=")
        check(sep and key in pending, "Нужна доступная проба в виде имя=значение")
        name, channel, args, width, cost = pending.pop(key)
        budget -= cost
        check(budget >= 0, "Стоимость открытых проб превышает бюджет")
        spec["data"].append([name, channel, args, value, width])
    spec["probes"] = list(pending.values())
    spec["budget"] = budget
    return study(spec)


def summary(r):
    a = r["structure"]
    print(
        "Ранг измерений",
        a["rank"],
        "• тождеств",
        len(a["identities"]),
        "• без помех",
        len(a["observables"]),
    )
    if "conflict" in r["fit"]:
        print("Исходные ограничения несовместимы")
    if "joint" in r:
        print("Общее обнуление", "исключено" if "conflict" in r["joint"] else "допустимо")
    for name, item in r["effects"].items():
        span = item["prior"]["range"]
        print(
            name,
            "…".join(span) if span else "не ограничен",
            "• ноль допустим" if item["null"] is not None else "• ноль исключён",
        )
        if d := item["design"]:
            print(
                "  План",
                ", ".join(d["selected"]) or "без новых измерений",
                "• скрытый модуль до",
                d["hidden"] or "∞",
                "• рассчитано",
                len(d["trials"]),
                "из",
                d["count"],
            )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas resolve", description="Предел различимости физического эффекта"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for action in ("audit", "replay", "resume"):
        mode.add_argument("--" + action, type=Path)
    mode.add_argument("--from-repair", type=Path)
    parser.add_argument("--metric", nargs=2, metavar=("U", "B"))
    parser.add_argument("--law", type=int)
    parser.add_argument("--budget", type=int)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if (
        bool(a.from_repair) != bool(a.metric)
        or (a.law is not None or a.budget is not None)
        and not a.from_repair
    ):
        parser.error("Используйте --from-repair и --metric U B вместе")
    if bool(a.read) != bool(a.resume):
        parser.error("Для --resume укажите --read")
    if a.audit and (a.emit or a.verify or a.json) or a.replay and a.json:
        parser.error("Для экспорта используйте --replay без --json")
    try:
        paths = {(a.model or a.audit or a.replay or a.resume or a.from_repair).resolve()}
        for path, ext in ((a.json, ".json"), (a.emit, ".lean")):
            if path:
                if path.resolve() in paths or path.suffix != ext:
                    parser.error("Проверьте путь для " + ext)
                paths.add(path.resolve())
        if a.audit:
            audit(json.loads(a.audit.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(a.replay)
            print("REPRODUCED")
        elif a.resume:
            r = observe(replay(a.resume), a.read)
        elif a.from_repair:
            from .repair import replay as replay_repair

            r = study(
                transfer(
                    replay_repair(a.from_repair),
                    a.metric,
                    a.law,
                    1 if a.budget is None else a.budget,
                )
            )
        else:
            r = study(tomllib.loads(a.model.read_text()))
        summary(r)
        if a.emit or a.verify:
            source = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(source, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, source)
        if a.json:
            lab.write_file(a.json, lab.encode(r))
        return 0
    except (
        OSError,
        ValueError,
        ArithmeticError,
        KeyError,
        TypeError,
        IndexError,
        RuntimeError,
        AttributeError,
    ) as exc:
        print(f"Ошибка resolve · {exc}", file=sys.stderr)
        return 1
