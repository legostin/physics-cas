"""Compile explicit 3+1 dimensional component models using the (+---) convention."""

import argparse
import json
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

from physics_cas.lab import write_file

ROOT = Path(__file__).resolve().parents[1]
AXES = "txyz"


def contraction(terms):
    return "".join(
        ("+" if sum(a != "t" for a in indices) % 2 == 0 else "-") + expr for indices, expr in terms
    ).lstrip("+")


def square(name):
    return contraction((a, f"{name}{a}^2") for a in AXES)


def dump(model):
    """Write tables in dependency order. This is a data builder, independent of the solver."""
    lines = []
    for key, value in model.items():
        if key not in ("gauge", "current", "let", "fixed"):
            lines.append(f"{key} = {json.dumps(value)}")
    for key in ("fixed", "let", "gauge", "current"):
        if key not in model:
            continue
        single = key in ("fixed", "let")
        for item in [model[key]] if single else model[key]:
            lines.extend(("", f"[{key}]" if single else f"[[{key}]]"))
            for name, expr in item.items():
                if name == "rows":
                    lines.append("rows = [")
                    lines.extend(f"  {json.dumps(row)}," for row in expr)
                    lines.append("]")
                else:
                    lines.append(f"{name} = {json.dumps(expr)}")
    return "\n".join(lines) + "\n"


def spin_two():
    def h(i, j):
        return "h" + "".join(sorted((i, j), key=AXES.index))

    H = [h(i, j) for i, j in combinations_with_replacement(AXES, 2)]
    macro = {"tr": contraction((i, h(i, i)) for i in AXES)}
    for a in AXES:
        macro["V" + a] = contraction((i, f"{h(i, a)}_{i}") for i in AXES)
        macro["T" + a] = contraction((i, f"{h(i, i)}_{a}") for i in AXES)
        macro["K" + a] = contraction(
            (i + j, f"{h(i, j)}_{a}^2") for i, j in product(AXES, repeat=2)
        )
    macro["K"] = contraction((a, "K" + a) for a in AXES)
    macro["mass"] = contraction((i + j, f"{h(i, j)}^2") for i, j in product(AXES, repeat=2))
    macro["VV"] = square("V")
    macro["VT"] = contraction((a, f"V{a}*T{a}") for a in AXES)
    macro["TT"] = square("T")
    generators = []
    for a in AXES:
        gen = {}
        for b in AXES:
            gen[h(a, b)] = ["0"] + [str(int(b == i) * (1 + int(a == b))) for i in AXES]
        generators.append(gen)
    params = ["a", "b", "c", "d", "f"]
    return {
        "axes": list(AXES),
        "fields": H,
        "parameters": params,
        "solve": params,
        "lagrangian": "K/2 + a*VV + b*VT + c*TT + d*mass + f*tr^2",
        "let": macro,
        "gauge": generators,
    }


def matter():
    # Real doublet (u,v), real singlet w and an electromagnetic potential.
    macro = {
        "X": "u^2+v^2",
        "W": "w^2",
        "AA": square("A"),
        "divA": contraction((i, f"A{i}_{i}") for i in AXES),
    }
    for i, j in combinations(AXES, 2):
        macro["F" + i + j] = f"A{j}_{i}-A{i}_{j}"
        macro["F" + j + i] = f"-F{i}{j}"
    for i in AXES:
        macro["U" + i] = f"u_{i}+e*A{i}*v"
        macro["V" + i] = f"v_{i}-e*A{i}*u"
    macro["FF"] = "2*(" + contraction((i + j, f"F{i}{j}^2") for i, j in combinations(AXES, 2)) + ")"
    macro["K"] = contraction((i, f"(u_{i}^2+v_{i}^2)") for i in AXES)
    macro["P"] = contraction((i, f"A{i}*(v*u_{i}-u*v_{i})") for i in AXES)
    macro["C"] = square("U") + "+" + square("V")
    macro["N"] = square("w_")
    gauge = {"u": ["-e*v"] + ["0"] * 4, "v": ["e*u"] + ["0"] * 4}
    for i in AXES:
        gauge["A" + i] = ["0"] + [str(int(i == j)) for j in AXES]

    def add_tensor(name, component):
        # Row nu contains the components J^mu_nu, with mu varying over t,x,y,z.
        currents.append({"name": name, "rows": [[component(i, j) for i in AXES] for j in AXES]})

    def diag(name, term):
        add_tensor(name, lambda i, j: term if i == j else "0")

    def up(i, term):
        return term if i == "t" else "-(" + term + ")"

    currents = []
    add_tensor(
        "flux",
        lambda i, j: up(
            i, "-(" + contraction((r, f"F{i}{r}*F{j}{r}") for r in AXES if r not in (i, j)) + ")"
        ),
    )
    diag("traceF", "FF")
    add_tensor("doublet", lambda i, j: up(i, f"U{i}*U{j}+V{i}*V{j}"))
    diag("traceC", "C")
    diag("massC", "X")
    add_tensor("singlet", lambda i, j: up(i, f"w_{i}*w_{j}"))
    diag("traceN", "N")
    diag("massN", "W")
    diag("contact", "X*W")
    data = {
        "axes": list(AXES),
        "fields": ["A" + i for i in AXES] + ["u", "v", "w"],
        "parameters": ["e", "k", "m", "n", "a", "b", "c", "d"],
        "solve": ["a", "b", "c", "d"],
        "lagrangian": "-FF/4 + (K+N-m^2*X-n^2*W-k*X*W)/2 + a*P + (b*AA*X+c*AA+d*divA^2)/2",
        "let": macro,
        "gauge": [gauge],
        "current": currents,
    }
    data["scan_zero"] = True
    return data


def models():
    return {
        "spin2": spin_two(),
        "matter": matter(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    for name, data in models().items():
        write_file(args.out / f"{name}.toml", dump(data))


if __name__ == "__main__":
    main()
