"""Tie anomaly-free charges to a broken Abelian symmetry and finite-range tests."""

import sympy as sp

from . import anomalies, currents, spectral_action, yukawa
from .exchange import FORMAT, Run
from .expressions import Expressions, symbols
from .synthesis import vector
from .synthesis_lean import Proof


class SpectralProof(Proof):
    def finish(self):
        return (
            super()
            .finish()
            .replace("import PhysicsCAS\n", "import PhysicsCAS\nimport PhysicsCAS.Spectra\n")
        )


def solve(data):
    spec = data["spectra"]
    if not isinstance(spec, dict):
        raise TypeError("Нужна таблица spectra")
    proof = SpectralProof()
    output = {"format": FORMAT, "sympy": sp.__version__, "input": data, "spectra": []}
    if set(data) == {"spectra"}:
        if set(spec) != {"vector_mass", "design"}:
            raise ValueError("Без токов задайте vector_mass и design")
        M = Expressions(()).parse(spec["vector_mass"])
        design = yukawa.design(spec["design"], M, proof)
        output["spectra"].append({"vector_mass": str(M), "design": design})
        return Run(output, proof)
    base, vac, models = compile_action(data)
    proof.blocks, proof.claims = base.proof.blocks, base.proof.claims
    bodies = base.report.get("bodies", {})
    output.update(currents=base.report["currents"], channels=data["channels"], bodies=bodies)
    for item, q, M in models:
        radii = ()
        if "design" in spec:
            item["design"] = yukawa.design(spec["design"], M, proof)
            radii = Expressions(()).vector(spec["design"]["radii"])
        item["action"] = spectral_action.analyze(vac, q, M, bodies, radii, proof)
        output["spectra"].append(item)
    return Run(output, proof)


def compile_action(data):
    """Classify observable current branches before choosing an inverse problem."""
    spec = data["spectra"]
    if (
        set(data) - {"spectra", "currents", "channels", "composition", "materials"}
        or "currents" not in data
    ):
        raise ValueError(
            "Для действия нужны currents и channels, допускаются composition и materials"
        )
    base = currents.solve({k: v for k, v in data.items() if k != "spectra"})
    channels = data["channels"]
    current = base.report["currents"]
    vac = spectral_action.linearize(spec, channels)
    g = Expressions(()).parse(spec.get("coupling"))
    if g <= 0:
        raise ValueError("Калибровочная связь должна быть положительной")
    h = spec["fields"][0]
    charges = data["currents"].get("insertions", {})
    if h not in charges:
        raise ValueError("Задайте заряд первой радиальной моды в currents.insertions")
    linear = sp.Matrix(anomalies.linear(charges[h], symbols(current["species"])))
    if current["status"] != "COMPLETE":
        raise ValueError("Нужны полностью классифицированные линейные ветви зарядов")
    groups = {}
    for index, branch in enumerate(current["branches"]):
        if len(branch["lifts"]) != 1 or branch["invisible"]:
            raise ValueError(
                "Для каждой ветви нужен единственный видимый ток без свободного скрытого заряда"
            )
        qh = abs(linear.dot(sp.Matrix(list(map(sp.Rational, branch["lifts"][0])))))
        if qh == 0:
            raise ValueError("Для нарушения симметрии нужен заряженный скаляр")
        groups.setdefault((branch["image"], qh), []).append(index)
    models = []
    for (image, qh), branches in groups.items():
        axis = base.report["images"][image]["vector_map"][0]
        q = g * sp.Matrix(list(map(sp.Rational, axis)))
        M = g * qh * vac.vev
        item = {
            "branches": branches,
            "radial_charge_abs": str(qh),
            "vector_mass": str(M),
            "vector_couplings": vector(q),
        }
        models.append((item, q, M))
    return base, vac, models


def summary(report):
    for model in report["spectra"]:
        print("Масса векторного поля ·", model["vector_mass"])
        if action := model.get("action"):
            print(
                "Ветви", model["branches"], "·", action["status"], "· условия", action["conditions"]
            )
            for s in action["solutions"]:
                print(" ", s["parameters"], "· полная компенсация", s["matched"])
                for p in s["spectrum"]:
                    print(
                        "  Масса",
                        p["mass"],
                        "· кратность",
                        p["multiplicity"],
                        "· скрыта",
                        p["invisible"],
                    )
        if design := model.get("design"):
            if design["choice"] is None:
                print("Точность расчёта недостаточна")
                continue
            best = design["trials"][design["choice"]]
            print("Расстояния ·", best["radii"], "· единственный оптимум", design["unique"])
            print("Верхняя оценка веса вне окна ≈", sp.N(sp.Rational(best["upper_weight"][1]), 10))
