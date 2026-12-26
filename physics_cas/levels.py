"""Observable laws and sharp forecasts from level energies and positive accelerations."""

import json

from . import lab, levels_fit, levels_laws
from .calibrate import display
from .levels_models import check, parse

FORMAT = "physics-cas/levels/1"


def study(spec, *, proof=None):
    p = parse(spec)
    before = levels_fit.fit(p, p.observed, proof)
    out = {
        "format": FORMAT,
        "input": spec,
        "states": list(p.states),
        "lines": {k: list(map(str, a)) for k, a in p.lines.items()},
        "forms": {
            k: {"top": list(map(str, v.top)), "bottom": list(map(str, v.bottom))}
            for k, v in p.forms.items()
        },
        "laws": levels_laws.discover(p, proof),
        "initial": before,
        "status": "forecast" if "targets" in before else "inconsistent",
    }
    if p.opened:
        check("targets" in before, "Сначала согласуйте исходные показания")
        after = levels_fit.fit(p, p.observed | p.opened, proof)
        out.update(after=after, status="retained" if "targets" in after else "refuted")
    return out


def observe(parent, data):
    check(parent["status"] in ("forecast", "retained"))
    spec = parent["input"]
    old = spec.get("opened", {})
    check(
        isinstance(data, dict)
        and data.keys() == {"opened"}
        and isinstance(data["opened"], dict)
        and data["opened"]
        and not old.keys() & data["opened"].keys(),
        "Можно открывать только новые показания",
    )
    return study(spec | {"opened": old | data["opened"]})


def audit(report, *, proof=None):
    r = study(report["input"], proof=proof)
    check(lab.encode(r) == lab.encode(report), "Отчёт levels не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Состояния", ", ".join(report["states"]))
    print("Связей между показаниями", len(report["laws"]))
    for law in report["laws"][:6]:
        parts = []
        for c, keys in law["terms"]:
            weight = abs(int(c))
            line = "*".join(([str(weight)] if not keys or weight != 1 else []) + keys)
            parts.append(("- " if int(c) < 0 else "+ " if parts else "") + line)
        text = " ".join(parts)
        print(text + " = 0" if len(text) <= 240 else "Связь для " + ", ".join(law["keys"]))
    for field, label in [("initial", "До проверки"), ("after", "Совместный результат")]:
        if field not in report:
            continue
        f = report[field]
        print(label)
        if "core" in f:
            print("Несовместимые показания", ", ".join(f["core"]["names"]))
        for k, x in f.get("targets", {}).items():
            iv = x["interval"]
            a, b = iv["ends"]
            l, r = iv["closed"]
            print(
                k,
                ("[" if l else "(")
                + (display(a) if a else "-∞")
                + ", "
                + (display(b) if b else "∞")
                + ("]" if r else ")"),
            )
        if "tolerance" in f:
            t = f["tolerance"]
            if t["status"] == "bracket":
                print(
                    "Множитель погрешностей",
                    "исключён",
                    display(t["excluded"]),
                    "достаточен",
                    display(t["feasible"]),
                )
            else:
                print("Согласованность центров", t["status"])
    print("Статус", report["status"])


def main(argv):
    from . import levels_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "levels",
        "Связи между ускорениями, энергиями состояний и показаниями часов",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=levels_lean,
    )
