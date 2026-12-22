"""Study 040. Independent finite-difference simulations in physical coordinates."""

from fractions import Fraction as Q

DT = Q(1, 8)
ERROR = Q(1, 10**7)
MODES = {
    "base": (1, "1/2"),
    "flat": (1, "1"),
    "mid": (1, "0"),
    "edge": (1, "-1"),
    "fine": (2, "1/2"),
    "high": (2, "-1/2"),
    "test": (2, "0"),
    "third": (1, "-1/2"),
}
PATTERNS = {
    "1": [1],
    "1/2": [2, 1, -1, -2, -1, 1],
    "0": [1, 0, -1, 0],
    "-1/2": [2, -1, -1],
    "-1": [1, -1],
}
DIRECTIONS = [["1", "0"], ["0", "1"]]


def profile(name):
    if name == "pulse":
        return {"step": "1", "values": ["1"] + ["0"] * 11}
    scale, c = MODES[name]
    return {"step": str(Q(1, scale)), "cosine": c, "size": 12 * scale}


def simulate(name, site, d, steps, order=3, model="HN", noise=True):
    if name == "pulse":
        scale = 1
        f = [Q(1)] + [Q(0)] * 11
    else:
        scale, c = MODES[name]
        pattern = PATTERNS[c]
        f = [Q(pattern[i % len(pattern)], pattern[0]) for i in range(12 * scale)]
    u, v = ([Q(a) * x for x in f] for a in d)
    last_u, last_v = u, v
    n = len(f)
    B = Q(1, 8)

    def lap(x, i):
        if order == 3:
            return (x[i - 1] - 2 * x[i] + x[(i + 1) % n]) * scale**2
        assert order == 5
        return (
            (-x[i - 2] + 16 * x[i - 1] - 30 * x[i] + 16 * x[(i + 1) % n] - x[(i + 2) % n])
            * scale**2
            / 12
        )

    out = []
    for t in range(steps):
        a, b = [], []
        for i in range(n):
            # Direct equations before elimination of h_tt. No search matrices.
            if model == "HN":
                acc = lap(u, i) + 2 * B**2 * u[i] - 4 * B * v[i]
                mag = lap(v, i) + B * acc
            else:
                assert model == "PR"
                acc = lap(u, i) - 4 * B * v[i]
                mag = lap(v, i) + B * lap(u, i)
            a.append(2 * u[i] - last_u[i] + DT**2 * acc)
            b.append(2 * v[i] - last_v[i] + DT**2 * mag)
        last_u, last_v, u, v = u, v, a, b
        row = []
        for j, x in enumerate((u[site], v[site])):
            e = ((3 * t + 5 * j + 2 * len(name) + int(Q(d[0]))) % 11 - 5) * ERROR / 6
            row.append(str(x + e if noise else x))
        out.append(row)
    return out


def readings(names, order=3, model="HN"):
    return {k: [simulate(k, 0, d, 1, order, model)[0] for d in DIRECTIONS] for k in names}


def reference(order, mu, full):
    K0 = [[mu, "1/2"], ["0", "0"]]
    K1 = [["1", "0"], ["1/8", "1"]]
    corr = [["1/12", "0"], ["1/96", "1/12"]]
    zero = [["0", "0"], ["0", "0"]]
    extra = corr if order == 5 else zero
    return [K0, K1, zero, extra] if full else [K0, K1, extra]


def problem(order=3, model="HN", coarse=False):
    names = ["base", "flat", "mid", "edge"]
    if not coarse:
        names += ["fine", "high"]
    tests = {
        "mode": ["test", 0, ["1", "-1"], 8],
        "pulse_test": ["pulse", 2, ["1", "0"], 6],
        "held": ["third", 0, ["0", "1"], 12],
        "repeat": ["base", 0, ["1", "0"], 4],
    }
    spec = {
        "fields": ["h", "b"],
        "terms": [[0, 0], [1, 0], [2, 0]] + ([] if coarse else [[2, 2]]),
        "profiles": {k: profile(k) for k in [*names, "test", "third", "pulse"]},
        "runs": {k: [k, 0, DIRECTIONS, 1] for k in names},
        "budget": 0 if coarse else 3,
        "dt": str(DT),
        "error": str(ERROR),
        "data": readings(["flat", "base", "edge"] if coarse else ["base"], order, model),
        "tests": tests,
    }
    return spec


def compare(order):
    return {"shifted": reference(order, "1/32", True), "truncated": reference(order, "0", True)}


def validate(spec, order=3, model="HN"):
    return {"observed": {k: simulate(*args, order, model) for k, args in spec["tests"].items()}}


SELECTED = ["edge", "fine", "high"]


def cases():
    seed = problem()
    extra = {"opened": readings(SELECTED)}
    fitted = seed | extra
    observed = validate(seed)

    def complete(order, model):
        s = problem(order, model)
        return (
            s
            | {"opened": readings(SELECTED, order, model), "references": compare(order)}
            | validate(s, order, model)
        )

    coarse = problem(5, coarse=True)
    studies = {
        "seed": seed,
        "fit": fitted,
        "checked": fitted | observed,
        "comparison": complete(3, "HN"),
        "corrected": complete(5, "HN"),
        "reverse": complete(3, "PR"),
        "coarse": coarse | validate(coarse, 5),
    }
    return studies, {"next": extra, "hidden": observed}


def rebuild(write=False):
    from pathlib import Path

    from physics_cas.drive_models import check
    from physics_cas.drive_search import serialize

    root = Path(__file__).resolve().parents[1] / "examples/waves"
    studies, parts = cases()
    for k, s in (studies | parts).items():
        text = serialize(s)
        path = root / (k + ".toml")
        if write:
            path.write_text(text)
        check(path.read_text() == text)
    return studies, parts


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    rebuild(p.parse_args().write)
