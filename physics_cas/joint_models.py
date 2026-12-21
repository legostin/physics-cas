"""Shared unknowns in constitutive laws, laboratory models and initial data."""

from dataclasses import dataclass

import sympy as sp

from .affine import Correlated, Form
from .expressions import symbols
from .measure_models import laboratory, radial
from .polytope import Signal
from .validated import Unresolved, integrate


@dataclass(frozen=True)
class Setup:
    system: object
    at: object
    initial: tuple
    probes: tuple


def prepare(data, model, scenes, probes, names):
    variables = symbols(list(names))
    spherical = data["kind"] == "radial"
    if spherical:
        free = variables if "flow" in model else ()
    else:
        if not isinstance(model.get("lab"), dict):
            raise ValueError("Укажите модель lab")
        declared = symbols(model["lab"].get("parameters", []))
        free = tuple(q for q in declared if q in variables)
    used = set()
    result = {}
    for label, scene in scenes.items():
        chosen = tuple(p for p in probes.values() if p.scene == label)
        if not chosen:
            continue
        if not isinstance(scene, dict) or not (spherical or isinstance(scene.get("initial"), dict)):
            raise ValueError("Проверьте начальные данные")
        fields = dict(scene if spherical else scene["initial"])
        refs = {k: v for k, v in fields.items() if isinstance(v, str) and v in names}
        for k in refs:
            if spherical and (k == "radius" or (k == "magnetic" and data["dimension"] != 4)):
                raise ValueError("Радиус должен быть известен, магнитный заряд допустим при D=4")
            fields[k] = "1" if spherical and k == "norm" else "0"
        if spherical:
            system, at, initial = radial(data["dimension"], model, fields, free)
            coords = ["norm", "slope", "electric", "magnetic"]
        else:
            system, at, initial = laboratory(
                model, scene | {"initial": fields}, data["outputs"], free
            )
            coords = list(map(str, system.inputs[1:]))
        state = list(initial)
        for k, v in refs.items():
            state[coords.index(k)] = v
            used.add(v)
        nodes = {*system.rates, *system.outputs.values(), *system.positive, *system.nonzero}
        for op, a, b in system.ops:
            if op != "c":
                nodes.update((a, b))
        for symbol in free:
            state.append(str(symbol))
            if system.inputs.index(symbol) in nodes:
                used.add(str(symbol))
        if any(p.channel not in system.outputs for p in chosen):
            raise ValueError("Неизвестный канал измерения")
        result[label] = Setup(Correlated(system, len(names)), at, tuple(state), chosen)
    if unused := set(names) - used:
        raise ValueError("Не используются параметры " + ", ".join(sorted(unused)))
    return result


def forecast(setups, names, box, groups, step, order):
    variables = {
        k: Form.variable(v, len(names), i) for i, (k, v) in enumerate(zip(names, box, strict=True))
    }
    predictions = {}
    for label, setup in setups.items():
        state = tuple(
            variables[v] if isinstance(v, str) else Form.constant(v, len(names))
            for v in setup.initial
        )
        try:
            values, _ = integrate(
                setup.system, setup.at, state, [p.at for p in setup.probes], step=step, order=order
            )
        except Unresolved as exc:
            raise Unresolved(f"{label} · {exc}") from exc
        for p in setup.probes:
            c, row, e = values[p.at][p.channel].fractions()
            # Change normalized coordinates back to the physical domain.
            coeffs = tuple(2 * q / (d.hi - d.lo) for q, d in zip(row, box, strict=True))
            intercept = c - sum(k * d.mid() for k, d in zip(coeffs, box, strict=True))
            predictions[p.name] = Signal(
                intercept, coeffs + tuple(sp.Integer(p.group == g) for g in groups), e
            )
    return predictions
