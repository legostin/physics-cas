"""Two-field inverse spectral problems and phase-free transmission forecasts."""

import json

from . import lab
from .channels_inverse import check, solve
from .channels_power import forecast

FORMAT = "physics-cas/channels/1"


def study(spec):
    check(isinstance(spec, dict))
    report = {"format": FORMAT, "input": spec}
    if "parent" in spec:
        from .channels_axial import compile_parent

        check(set(spec) <= {"parent", "probe"})
        model, units, row = compile_parent(spec["parent"])
        report.update(spectrum=model, transport=units)
    else:
        check(set(spec) <= {"spectrum", "transport"} and "spectrum" in spec)
        model = spec["spectrum"]
        units = spec.get("transport")
        check("transport" not in spec or isinstance(units, dict))
    inv, models, coords = solve(model)
    report["inverse"] = inv
    if units is not None:
        check(inv["status"] == "unique", "Для переноса нужна однозначная вещественная модель")
        report["power"] = forecast(model, coords, models[0], units)
    if "probe" in spec:
        from .channels_scatter import probe

        report["observation"] = probe(row, units, report["power"], spec["probe"])
    return report


def from_duality(parent, data):
    check(
        "pairs" in parent
        and "probe" not in parent
        and isinstance(data, dict)
        and "duality" not in data
    )
    return study({"parent": data | {"duality": parent["input"]}})


def observe(parent, data):
    check(isinstance(data, dict))
    spec = parent["input"]
    if "parent" in spec:
        check(set(data) == {"probe"} and "probe" not in spec)
        return study(spec | data)
    check(
        set(data) == {"calibration"}
        and isinstance(data["calibration"], list)
        and data["calibration"]
    )
    model = spec["spectrum"]
    return study(
        spec
        | {"spectrum": model | {"calibration": model.get("calibration", []) + data["calibration"]}}
    )


def audit(report):
    new = study(report["input"])
    check(lab.encode(new) == lab.encode(report), "Не воспроизводится отчёт channels")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    r = report["inverse"]
    print(r["status"], r["count"], r["scope"])
    for m in r["models"][:6]:
        print(m)
    if "power" in report:
        print("Общий баланс", report["power"]["balance"])
        for k, v in report["power"]["targets"].items():
            print(k, v)
    for run in report.get("observation", []):
        print(run["frequency"], run["test"])


def main(argv):
    from . import channels_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "channels",
        "Восстановление двух связанных полей по спектру",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=channels_lean,
    )
