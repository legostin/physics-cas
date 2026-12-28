"""Implications of an entire family of two harmonic modes for a second instrument."""

import json
from fractions import Fraction as Q

from . import lab, mixing, relay, relay_fit
from .calibrate import display
from .levels_models import number
from .mixing_cover import check
from .predict_cover import setup, verify

FORMAT = "physics-cas/predict/1"


def study(spec):
    p, turn, models = setup(spec)
    query = "change" if "maximum" in spec["target"] else "joint"
    status = "source_refuted" if p.model["status"] == "refuted" else "unresolved"
    result = {
        "format": FORMAT,
        "input": spec,
        "query": query,
        "turn": turn.facts(),
        "models": models,
        "source_constraints": len(p.source),
        "target_constraints": len(p.target),
    }
    if "witness" in spec:
        from .predict_witness import witness

        trial = witness(spec, p)
        check(trial["status"] != "counterexample" or status != "source_refuted")
        return result | trial
    if "certificate" in spec:
        check("box" in p.model, "Для таких параметров нет конечной области проверки")
        result["cover"] = z = verify(p, spec["certificate"])
        status = "implied" if query == "change" else "incompatible"
        if not z["with_target"]:
            status = "source_refuted"
    return result | {"status": status}


def observe(parent, extra):
    check(
        parent["status"] == "unresolved"
        and isinstance(extra, dict)
        and extra.keys() in ({"certificate"}, {"witness"})
    )
    return study(parent["input"] | extra)


def control(parent, request):
    """Pose a test of strict ordering, or of matching the constant control.

    The response, observations and scale are copied from one relay profile.
    An epoch converts absolute times into the coordinates of the new source.
    """
    check(isinstance(request, dict) and request.keys() == {"channel", "profile", "epoch", "ask"})
    label = request["channel"]
    check(label in parent["channels"])
    c = parent["channels"][label]
    gain = c["profiles"][request["profile"]]
    check(Q(gain) != 0)
    rows = relay.readings(parent["input"]["observations"][label])
    origin = number(request["epoch"])
    k = Q(c["null"]["some"]["required"][0])
    ask = request["ask"]
    if ask == "order":
        check(k > 0)
        table = {i: (r.y - r.rounding, r.y + r.rounding, r.sigma) for i, r in rows.items()}
        a, b = relay_fit.level(table, k)["active"]
        if Q(gain) < 0:
            a, b = b, a

        def window(key):
            r = rows[key]
            return [str((r.l + r.r) / 2 - origin), str((r.r - r.l) / 2)]

        return {"first": window(a), "last": window(b), "maximum": "0"}
    check(ask in ("some", "center", "all"))
    return {
        "response": gain,
        "gate": str(k),
        "sampling": ask,
        "rows": {
            i: list(map(str, (r.l - origin, r.r - origin, r.y, r.sigma, r.rounding)))
            for i, r in rows.items()
        },
    }


def generate(parent, extra):
    check(isinstance(extra, dict))
    if parent["format"] == mixing.FORMAT:
        check(parent["mode"] == "cover" and parent["status"] == "unresolved")
        check(extra.keys() == {"sampling", "target"})
        return study(extra | {"source": parent["input"]})
    check(parent["format"] == relay.FORMAT and "channels" in parent)
    check(extra.keys() == {"sampling", "source", "compare"})
    return study(
        {
            "source": extra["source"],
            "sampling": extra["sampling"],
            "target": control(parent, extra["compare"]),
        }
    )


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Не воспроизводится вывод о втором приборе")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    status = report["status"]
    target = report["input"]["target"]
    if status == "implied":
        print(
            "При выполнении исходных условий изменение сигнала строго больше",
            display(str(target["maximum"])),
        )
    elif status == "incompatible":
        print(
            "Исходные условия и второй ряд несовместимы при допуске", display(str(target["gate"]))
        )
    elif status == "source_refuted":
        print("Исходные условия противоречивы уже без второго ряда")
    elif status == "counterexample":
        print("Найден проверенный пример совместимости при общем сигнале")
    elif status == "unconfirmed":
        print("Совместимость предложенной траектории не подтверждена")
    else:
        print("Вопрос открыт")
    if "cover" in report:
        out = report["cover"]
        print("Проверено областей", out["leaves"], "и матриц", out["matrices"])


def main(argv):
    from . import predict_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "predict",
        "Необходимый отклик второго прибора",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=predict_lean,
    )
