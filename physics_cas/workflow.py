"""Replayable, typed research steps. Recorded workflows never read external inputs."""

import argparse
import json
import sys
import tomllib
from pathlib import Path

from . import commands, lab
from .bridge_models import num
from .expressions import symbols

FORMAT = "physics-cas/workflow/1"
ROOTS = (
    "lab",
    "response",
    "power",
    "optics",
    "duality",
    "latent",
    "campaign",
    "revise",
    "coherence",
    "calibrate",
    "orbit",
    "levels",
    "origin",
    "mirror",
    "tone",
    "sweep",
    "budget",
    "anchor",
    "holdout",
    "hierarchy",
    "alignment",
    "mixing",
    "relay",
    "predict",
    "shield",
    "vacuum",
    "evolve",
    "segment",
    "virial",
    "saddle",
    "assay",
    "torus",
    "casimir",
    "radiative",
    "exposure",
    "pendulum",
    "drift",
    "phase",
    "poles",
    "sumrule",
    "opacity",
    "tension",
    "polygon",
    "hessian",
    "twins",
    "deform",
    "valley",
    "escape",
    "facet",
    "barrier",
    "flux",
    "dilation",
    "matching",
    "isotone",
    "rescale",
    "ceiling",
    "ratio",
    "tradeoff",
    "rosen",
    "pulses",
    "beams",
    "edges",
    "sampling",
    "prolong",
    "trace",
    "separate",
    "crossing",
    "copies",
    "paramfit",
    "reciprocity",
    "intensity",
    "amplitude",
    "resilient",
    "collision",
    "hidden",
    "polar",
    "atlas",
    "causality",
    "extend",
    "uplift",
    "channels",
    "index",
    "implicit",
    "tube",
    "curved",
    "scatter",
    "field",
    "waves",
    "feedback",
    "enclose",
    "drive",
    "passive",
    "repair",
    "scaling",
    "bridge",
)
OPS = {"join", "run", "observe", "export"}


def require(ok, msg="Проверьте шаг сценария"):
    if not ok:
        raise ValueError(msg)


def submit(step, reports):
    ops = OPS.intersection(step)
    require(len(ops) == 1, "Нужна одна операция run, observe, export или join")
    op = next(iter(ops))
    source = step[op]
    if op == "join":
        require(set(step) <= {"name", "join", "data", "expect", "via"} and isinstance(source, list))
        via = step.get("via", "response")
        require(
            via in ("response", "power", "tone", "budget", "evolve", "segment"),
            "Неизвестная операция сравнения",
        )
        symbols(source)
        data = step["data"]
        if via in ("evolve", "segment"):
            return commands.engine(via).join({k: reports[k] for k in source}, data)
        if via in ("tone", "budget"):
            require(len(source) == 2 and isinstance(data, dict))
            return commands.engine(via).join(reports[source[0]], reports[source[1]], data)
        require(set(data["models"]) == set(source), "Укажите условия для каждой модели")
        merged = {}
        for key in source:
            r = reports[key]
            kind = commands.FORMATS[r["format"]]
            spec = data["models"][key]
            require(kind in ("waves", "feedback", "lab") and not {"model", "engine"} & set(spec))
            if kind == "lab":
                require(r["status"] == "SYMBOLIC")
            merged[key] = dict(spec, model=r["input"], engine=kind)
        return commands.engine(via).study(data | {"models": merged})
    require(isinstance(source, str))
    attrs = {k: v for k, v in step.items() if k not in ("name", op, "expect")}
    data = attrs.get("data")
    if op == "run":
        require(source in ROOTS and set(attrs) == {"data"} and isinstance(data, dict))
        if source in ("field", "curved"):
            return commands.engine(source).experiment(data).report
        return lab.compute(data) if source == "lab" else commands.engine(source).study(data)

    require(source in reports, "Шаг должен ссылаться на уже рассчитанный результат")
    parent = reports[source]
    kind = commands.FORMATS[parent["format"]]
    api = commands.engine(kind)
    if op == "observe" and kind == "resilient" and "simulate" in attrs:
        require({"simulate"} <= set(attrs) <= {"simulate", "data"})
        model = reports[attrs["simulate"]]
        require(commands.FORMATS[model["format"]] == "hidden")
        if "data" in attrs:
            require(isinstance(data, dict) and set(data) == {"overrides"})
        return api.simulate(parent, model, data["overrides"] if data else None)
    if op == "observe" and kind in ("polar", "collision") and "simulate" in attrs:
        require(set(attrs) == {"simulate"})
        model = reports[attrs["simulate"]]
        require(
            commands.FORMATS[model["format"]] == ("hidden" if kind == "collision" else "causality")
        )
        return api.simulate(parent, model)
    if op == "observe":
        require(set(attrs) == {"data"} and isinstance(data, dict) and data)
        if kind in (
            "waves",
            "response",
            "power",
            "scatter",
            "optics",
            "tube",
            "duality",
            "latent",
            "campaign",
            "revise",
            "coherence",
            "calibrate",
            "orbit",
            "levels",
            "origin",
            "mirror",
            "tone",
            "sweep",
            "budget",
            "reciprocity",
            "anchor",
            "holdout",
            "hierarchy",
            "alignment",
            "mixing",
            "relay",
            "predict",
            "shield",
            "vacuum",
            "evolve",
            "segment",
            "virial",
            "saddle",
            "assay",
            "torus",
            "casimir",
            "radiative",
            "exposure",
            "pendulum",
            "drift",
            "phase",
            "poles",
            "sumrule",
            "opacity",
            "tension",
            "polygon",
            "hessian",
            "twins",
            "deform",
            "valley",
            "escape",
            "facet",
            "barrier",
            "flux",
            "dilation",
            "matching",
            "isotone",
            "rescale",
            "ceiling",
            "ratio",
            "tradeoff",
            "rosen",
            "pulses",
            "beams",
            "edges",
            "sampling",
            "prolong",
            "trace",
            "separate",
            "crossing",
            "copies",
            "paramfit",
            "intensity",
            "amplitude",
            "resilient",
            "collision",
            "hidden",
            "polar",
            "atlas",
            "causality",
            "extend",
            "uplift",
            "channels",
            "index",
            "implicit",
            "enclose",
        ):
            return api.observe(parent, data)
        if kind == "drive":
            require(set(data) == {"data"})
            return api.observe(parent, data["data"])
        require(kind in ("passive", "repair", "feedback", "bridge", "scaling"))
        require(
            set(data) == {"readings"} and isinstance(data["readings"], list) and data["readings"]
        )
        follow = api.follow if kind == "scaling" else api.observe
        return follow(parent, data["readings"])

    if kind == "segment" and attrs.get("via") == "saddle":
        require(set(attrs) == {"via", "data"})
        return commands.engine("saddle").generate(parent, attrs["data"])
    if kind == "evolve" and attrs.get("via") == "segment":
        require(set(attrs) == {"via", "data"})
        return commands.engine("segment").generate(parent, attrs["data"])
    if kind == "vacuum" and attrs.get("via") == "virial":
        require(set(attrs) == {"via", "data"})
        return commands.engine("virial").generate(parent, attrs["data"])
    if kind == "vacuum" and attrs.get("via") == "torus":
        require(set(attrs) == {"via", "data"})
        return commands.engine("torus").generate(parent, attrs["data"])
    if kind == "torus" and attrs.get("via") == "casimir":
        require(set(attrs) == {"via", "data"})
        return commands.engine("casimir").generate(parent, attrs["data"])
    if kind == "torus" and attrs.get("via") == "radiative":
        require(set(attrs) == {"via", "data"})
        return commands.engine("radiative").generate(parent, attrs["data"])
    if kind == "radiative" and attrs.get("via") == "exposure":
        require(set(attrs) == {"via", "data"})
        return commands.engine("exposure").generate(parent, attrs["data"])
    if kind == "exposure" and attrs.get("via") == "pendulum":
        require(set(attrs) == {"via", "data"})
        return commands.engine("pendulum").generate(parent, attrs["data"])
    if kind == "exposure" and attrs.get("via") == "drift":
        require(set(attrs) == {"via", "data"})
        return commands.engine("drift").generate(parent, attrs["data"])
    if kind == "drift" and attrs.get("via") == "phase":
        require(set(attrs) == {"via", "data"})
        return commands.engine("phase").generate(parent, attrs["data"])
    if kind == "phase" and attrs.get("via") == "poles":
        require(set(attrs) == {"via", "data"})
        return commands.engine("poles").generate(parent, attrs["data"])
    if kind == "poles" and attrs.get("via") == "sumrule":
        require(set(attrs) == {"via", "data"})
        return commands.engine("sumrule").generate(parent, attrs["data"])
    if kind == "exposure" and attrs.get("via") == "opacity":
        require(set(attrs) == {"via", "data"})
        return commands.engine("opacity").generate(parent, attrs["data"])
    if kind == "torus" and attrs.get("via") == "tension":
        require(set(attrs) == {"via", "data"})
        return commands.engine("tension").generate(parent, attrs["data"])
    if kind == "tension" and attrs.get("via") == "polygon":
        require(set(attrs) == {"via", "data"})
        return commands.engine("polygon").generate(parent, attrs["data"])
    if kind in ("exposure", "pendulum") and attrs.get("via") == "hessian":
        require(set(attrs) == {"via", "data"})
        return commands.engine("hessian").generate(parent, attrs["data"])
    if kind == "pendulum" and attrs.get("via") == "twins":
        require(set(attrs) == {"via", "data"})
        return commands.engine("twins").generate(parent, attrs["data"])
    if kind in ("twins", "deform") and attrs.get("via") == "deform":
        require(set(attrs) == {"via", "data"})
        return commands.engine("deform").generate(parent, attrs["data"])
    if kind == "twins" and attrs.get("via") == "valley":
        require(set(attrs) == {"via", "data"})
        return commands.engine("valley").generate(parent, attrs["data"])
    if kind == "valley" and attrs.get("via") == "escape":
        require(set(attrs) == {"via", "data"})
        return commands.engine("escape").generate(parent, attrs["data"])
    if kind == "escape" and attrs.get("via") == "facet":
        require(set(attrs) == {"via", "data"})
        return commands.engine("facet").generate(parent, attrs["data"])
    if kind == "vacuum" and attrs.get("via") == "evolve":
        require(set(attrs) == {"via", "data"})
        return commands.engine("evolve").generate(parent, attrs["data"])
    if kind == "shield" and attrs.get("via") == "vacuum":
        require(set(attrs) == {"via", "data"})
        return commands.engine("vacuum").generate(parent, attrs["data"])
    if kind in ("reciprocity", "predict", "mixing") and attrs.get("via") == "shield":
        require(set(attrs) == {"via", "data"})
        return commands.engine("shield").generate(parent, attrs["data"])
    if kind in ("mixing", "relay") and attrs.get("via") == "predict":
        require(set(attrs) == {"via", "data"})
        return commands.engine("predict").generate(parent, attrs["data"])
    if kind == "mixing" and attrs.get("via") == "relay":
        require(set(attrs) == {"via", "data"})
        return commands.engine("relay").generate(parent, attrs["data"])
    if kind in ("reciprocity", "alignment", "hierarchy") and attrs.get("via") == "mixing":
        require(set(attrs) == {"via", "data"})
        return commands.engine("mixing").generate(parent, attrs["data"])
    if kind in ("reciprocity", "anchor", "hierarchy") and attrs.get("via") == "alignment":
        require(set(attrs) == {"via", "data"})
        return commands.engine("alignment").generate(parent, attrs["data"])
    if kind in ("reciprocity", "holdout") and attrs.get("via") == "hierarchy":
        require(set(attrs) == {"via", "data"})
        return commands.engine("hierarchy").generate(parent, attrs["data"])
    if kind == "reciprocity" and attrs.get("via") == "anchor":
        require(set(attrs) == {"via", "data"})
        return commands.engine("anchor").generate(parent, attrs["data"])
    if kind == "mirror" and attrs.get("via") == "reciprocity":
        require(set(attrs) <= {"via", "data"})
        return commands.engine("reciprocity").generate(parent, attrs.get("data", {}))
    if kind == "levels" and attrs.get("via") == "origin":
        from .origin_levels import from_levels

        require(set(attrs) == {"via", "data"})
        return commands.engine("origin").study(from_levels(parent, data))
    if kind == "calibrate" and attrs.get("via") == "orbit":
        from .orbit_models import from_calibrate

        require(set(attrs) == {"via", "data"})
        return commands.engine("orbit").study(from_calibrate(parent, data))
    if kind == "coherence" and attrs.get("via") == "calibrate":
        from .calibrate_models import from_coherence

        require(set(attrs) == {"via", "data"})
        return commands.engine("calibrate").study(from_coherence(parent, data))
    if kind == "revise" and attrs.get("via") == "coherence":
        from .coherence_models import from_revise

        require(set(attrs) == {"via", "data"})
        return commands.engine("coherence").study(from_revise(parent, data))
    if kind == "campaign" and attrs.get("via") == "revise":
        from .revise_models import from_campaign

        require(set(attrs) == {"via", "data"})
        return commands.engine("revise").study(from_campaign(parent, data))
    if kind == "latent" and attrs.get("via") == "campaign":
        require(
            set(attrs) == {"via", "data"}
            and isinstance(data, dict)
            and "latent" not in data
            and parent["objective"] == "predict"
        )
        return commands.engine("campaign").study({"latent": parent["input"], **data})
    if kind == "intensity" and attrs == {"via": "amplitude"}:
        from .intensity_series import factor

        return factor(parent)
    if kind == "amplitude" and attrs.get("via") == "intensity":
        require(set(attrs) == {"via", "data"} and isinstance(data, dict) and set(data) == {"pairs"})
        return commands.engine("intensity").study({"amplitude": parent["input"], **data})
    if kind == "resilient" and attrs == {"via": "amplitude"}:
        return commands.engine("amplitude").study({"measurements": parent["input"]})
    if kind == "amplitude" and attrs.get("via") == "amplitude":
        require(
            set(attrs) == {"via", "data"}
            and isinstance(data, dict)
            and ("weights" in data or "shadow" in data)
        )
        return api.observe(parent, data)
    if (
        kind in ("collision", "enclose", "repair", "amplitude", "intensity")
        and attrs.get("via") == "resilient"
    ):
        require(set(attrs) == {"via", "data"} and isinstance(data, dict) and kind not in data)
        return commands.engine("resilient").study({kind: parent["input"], **data})
    if kind == "causality" and attrs.get("via") == "atlas":
        require(set(attrs) == {"via", "data"})
        return commands.engine("atlas").from_radial(parent, data)
    if kind == "collision" and attrs == {"via": "hidden"}:
        return api.recover(parent)
    if kind == "hidden" and attrs.get("via") == "collision":
        require(set(attrs) == {"via", "data"} and isinstance(data, dict) and "hidden" not in data)
        return commands.engine("collision").study({"hidden": parent["input"], **data})
    if kind == "hidden":
        require(set(attrs) == {"via", "data"} and attrs["via"] in ("hidden", "causality"))
        return api.dress(parent, data) if attrs["via"] == "hidden" else api.to_cone(parent, data)
    if kind == "atlas" and attrs.get("via") == "polar":
        require(set(attrs) == {"via", "data"})
        return commands.engine("polar").from_atlas(parent, data)
    if kind == "atlas" and attrs.get("via") == "causality":
        require(set(attrs) == {"via", "data"})
        return api.predict(parent, data)
    if kind == "extend" and attrs.get("via") == "causality":
        require(set(attrs) == {"via", "data"})
        return commands.engine("causality").from_extend(parent, data)
    if kind == "uplift" and attrs.get("via") == "extend":
        require(set(attrs) == {"via", "data"})
        return commands.engine("extend").from_uplift(parent, data)
    if kind == "channels" and attrs.get("via") == "uplift":
        require(set(attrs) == {"via"})
        return commands.engine("uplift").from_channels(parent)
    if kind == "duality" and attrs.get("via") == "channels":
        require(set(attrs) == {"via", "data"})
        return commands.engine("channels").from_duality(parent, data)
    if kind == "curved" and attrs.get("via") == "duality":
        require(set(attrs) == {"via", "data"})
        return commands.engine("duality").from_curved(parent, data)
    if kind == "implicit" and attrs.get("via") == "index":
        require(set(attrs) == {"via", "data"})
        return commands.engine("index").from_implicit(parent, data)
    if kind == "tube" and attrs.get("via") == "implicit":
        require(set(attrs) == {"via", "data"})
        return commands.engine("implicit").from_tube(parent, data)
    if kind == "tube":
        require(set(attrs) == {"data"})
        return commands.engine("curved").experiment(api.export(parent, data)).report
    if kind in ("scatter", "optics"):
        require(set(attrs) == {"data"})
        return commands.engine("field").experiment(api.export(parent, data)).report
    if kind == "waves":
        require(set(attrs) == {"mode"})
        return lab.compute(api.export(parent, num(attrs["mode"])))
    if kind == "feedback":
        require(not attrs)
        return lab.compute(api.export(parent))
    if kind == "scaling":
        require(set(attrs) == {"index", "axis"} and type(attrs["index"]) is int)
        return lab.compute(tomllib.loads(api.export(parent, attrs["index"], attrs["axis"])))
    if kind == "bridge":
        require(
            set(attrs) == {"index", "domains", "circular"}
            and type(attrs["index"]) is int
            and type(attrs["circular"]) is bool
        )
        symbols(attrs["domains"])
        _, model = api.export(parent, attrs["index"], attrs["domains"], attrs["circular"])
        return lab.compute(tomllib.loads(model))
    require(kind in ("enclose", "drive") and isinstance(data, dict))
    drive = commands.engine("drive")
    if kind == "enclose":
        require(set(attrs) == {"data"})
        spec = api.export(parent, data)
    else:
        require(set(attrs) <= {"data", "group"})
        spec = api.design_input(parent, data, attrs.get("group"))
    return drive.study(spec)


def expect(result, conditions):
    require(isinstance(conditions, dict))
    for key, target in conditions.items():
        value = result
        for k in key.split("."):
            if isinstance(value, list):
                require(k.isdecimal() and int(k) < len(value), "Нет элемента " + key)
                value = value[int(k)]
            else:
                require(isinstance(value, dict) and k in value, "Нет поля " + key)
                value = value[k]
        require(lab.encode(value) == lab.encode(target), f"Не выполнен критерий {key} = {target!r}")


def study(steps, prior=None):
    """Consume steps lazily. Verify the complete prefix before loading the next input."""
    report = {"format": FORMAT, "steps": [], "results": {}}
    if prior is not None:
        require(prior["format"] == FORMAT and isinstance(prior["steps"], list) and prior["steps"])
    for step in steps:
        require(len(report["steps"]) < 64 and isinstance(step, dict))
        name = step["name"]
        symbols([name])
        require(name not in report["results"], "Повтор имени " + name)
        try:
            result = submit(step, report["results"])
            expect(result, step.get("expect", {}))
        except (
            ValueError,
            LookupError,
            TypeError,
            ArithmeticError,
            AttributeError,
            RuntimeError,
        ) as exc:
            raise ValueError(f"Шаг {name} · {exc}") from exc
        report["results"][name] = result
        report["steps"].append(step)
        if prior is not None and len(report["steps"]) == len(prior["steps"]):
            require(
                lab.encode(report) == lab.encode(prior), "Изменилась сохранённая часть исследования"
            )
            prior = None
    require(report["steps"] and prior is None, "Не воспроизведены все сохранённые шаги")
    return report


def run(path, through=None, prior=None):
    manifest = tomllib.loads(path.read_text())
    require(set(manifest) == {"steps"} and isinstance(manifest["steps"], list))
    steps = manifest["steps"]
    require(1 <= len(steps) <= 64 and all(isinstance(s, dict) for s in steps))
    names = [s["name"] for s in steps]
    symbols(names)
    if through is not None:
        require(through in names, "Нет шага " + through)
        steps = steps[: names.index(through) + 1]

    def resolve():
        for entry in steps:
            step = entry.copy()
            require("data" not in step, "Укажите файл TOML через file")
            if "file" in step:
                source = path.parent / step.pop("file")
                require(source.suffix == ".toml")
                step["data"] = tomllib.loads(source.read_text())
            yield step

    return study(resolve(), prior)


def replay(path):
    saved = json.loads(path.read_text())
    require(saved["format"] == FORMAT and isinstance(saved["steps"], list))
    return study(saved["steps"], saved)


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas workflow", description="Воспроизводимый сценарий исследования"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("manifest", nargs="?", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--through")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--extract")
    args = parser.parse_args(argv)
    if args.replay and (args.through or args.resume or (args.json and not args.extract)):
        parser.error("--replay проверяет весь сценарий. Для записи выберите --extract")
    if args.extract is not None and not args.json:
        parser.error("Для --extract укажите --json")
    if args.json and (
        args.json.suffix != ".json"
        or args.json.resolve()
        in {p.resolve() for p in [args.manifest, args.replay, args.resume] if p}
    ):
        parser.error("Укажите отдельный файл JSON")
    try:
        if args.replay:
            r = replay(args.replay)
            print("REPRODUCED")
        else:
            prior = json.loads(args.resume.read_text()) if args.resume else None
            r = run(args.manifest, args.through, prior)
        for s in r["steps"]:
            name = s["name"]
            result = r["results"][name]
            print(
                name,
                "•",
                commands.FORMATS[result["format"]],
                "• критериев",
                len(s.get("expect", {})),
            )
        if args.json:
            output = r if args.extract is None else r["results"][args.extract]
            lab.write_file(args.json, lab.encode(output))
        return 0
    except (
        OSError,
        ValueError,
        TypeError,
        LookupError,
        ArithmeticError,
        RuntimeError,
        AttributeError,
    ) as exc:
        print(f"Ошибка workflow · {exc}", file=sys.stderr)
        return 1
