"""Study 036. Controlled two-field excitations of the frozen axial operator."""

from fractions import Fraction as Q
from pathlib import Path

from physics_cas.contrast import dot

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/feedback"
MATRIX = ((Q(225, 16), Q(9, 4)), (Q(9, 4), Q(129, 16)))
COMMON = (Q(3), Q(1))
ORTHO = (Q(-1), Q(3))


def vec(x):
    return list(map(str, x))


def measured(x, w):
    return dot(w, tuple(dot(r, x) for r in MATRIX))


def axial(*, width="0.01", budget=2):
    e, g = [1, 0], [0, 1]
    probes = []
    for tag, vec0 in (("same", COMMON), ("tilt", (3, -1)), ("flip", (1, 3)), ("cross", ORTHO)):
        for name, w in (("E", e), ("G", g)):
            probes.append([tag + name, vec(vec0), ["0"], vec(w), width, 1])
    data = []
    for i, (name, w) in enumerate((("E", e), ("G", g))):
        data.append(["source" + name, ["0", "0"], ["1"], vec(w), str(-COMMON[i]), "0"])
        data.append(["initial" + name, vec(COMMON), ["0"], vec(w), str(measured(COMMON, w)), "0"])
    return {
        "fields": ["E", "G"],
        "inputs": ["drive"],
        "limit": "20",
        "data": data,
        "budget": budget,
        "probes": probes,
        "forecasts": [
            ["common", "1/2", ["0", "0"], ["0", "0"], ["1"], vec(g)],
            ["toG", "1/4", vec(e), ["0", "0"], ["0"], vec(g)],
            ["toE", "1/4", vec(g), ["0", "0"], ["0"], vec(e)],
        ],
    }


def reveal(s, labels):
    return [
        r[0] + "=" + str(measured(tuple(map(Q, r[1])), tuple(map(Q, r[3]))))
        for r in s["probes"]
        if r[0] in labels
    ]


R0 = Q(9, 4)
CHARGE = Q(9, 16)
STEPS = [Q(1, i) for i in (128, 64, 32, 16, 12, 8)]


def diagonal(r):
    h = (1 - 2 / r + CHARGE**2 / r**2) / r**3
    return h / (Q(100, 6561)) * (6 * r - 6 + 4 * CHARGE**2 / r)


def echo(*, err="1/10000", selected=()):
    rows = []
    for h in STEPS:
        values = [str(diagonal(R0 + s * h)) for s in (-1, 1)] if h in selected else ["?", "?"]
        rows.append([str(h), *values, err])
    return {
        "kind": "echo",
        "diagonal": ["129/16", err],
        "fourth": ["43335/512", "1/100"],
        "spatial": {
            "operator": ["2025/1024", "495/128"],
            "third": "80",
            "fourth": "165",
            "samples": rows,
        },
    }


def mediated():
    matrix = ((4, 0, 1), (0, 6, 1), (1, 1, 8))
    rows = []
    for j in range(3):
        for i in range(3):
            rows.append(
                [
                    f"p{i}{j}",
                    [str(int(k == j)) for k in range(3)],
                    [],
                    [str(int(k == i)) for k in range(3)],
                    str(matrix[i][j]),
                    "0",
                ]
            )
    return {
        "fields": ["E", "G", "Z"],
        "limit": "10",
        "data": rows,
        "forecasts": [["mediated", "1/2", ["1", "0", "0"], ["0", "0", "0"], [], ["0", "1", "0"]]],
    }


def revealed(names, *, width="0.01"):
    s = axial(width=width)
    s["data"].extend(
        [*r[:4], str(measured(tuple(map(Q, r[1])), tuple(map(Q, r[3])))), width]
        for r in s["probes"]
        if r[0] in names
    )
    s["probes"] = [r for r in s["probes"] if r[0] not in names]
    s["budget"] -= len(names)
    return s


def cases():
    one = revealed(["crossE"])
    labels = ["crossE", "crossG"]
    return {
        "source": axial(),
        "single": one,
        "both": revealed(labels),
        "exact": revealed(labels, width="0"),
        "mediated": mediated(),
        "blind": echo(),
        "echo": echo(selected=[Q(1, 16)]),
        "coarse": echo(err="1/100", selected=STEPS),
    }


def rebuild(write=False):
    from physics_cas.feedback_models import check

    from .profile_inputs import serialize

    for name, model in cases().items():
        header = (
            "Synthetic two-channel axial benchmark."
            if name != "mediated"
            else "Three fields with an intermediate mode."
        )
        text = serialize(model, header).replace(
            "research.profile_examples", "research.feedback_inputs"
        )
        path = EXAMPLES / (name + ".toml")
        if write:
            path.write_text(text)
        check(path.read_text() == text)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    rebuild(parser.parse_args().write)
