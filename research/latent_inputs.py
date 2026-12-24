"""Raw Yb shifts in Hz, dimensionless nuclear mass ratios and response factors."""

from fractions import Fraction as Q

# Door et al., arXiv:2403.07792v2, table I, cols 3,5,7.
MASS = ["0.976715921749", "0.988355799258", "1.011649212140", "1.023305557965"]
LINES = {
    "nm411": (
        "identity",
        ["2179098868.0", "2044851281.0", "1583064149.3", "1509053195.8"],
        ["5.3", "4.9", "4.8", "4.7"],
    ),
    "nm467": (
        "identity",
        ["-4438159671.1", "-4149190501.1", "-3132320458.1", "-2976392045.3"],
        ["15.7"] * 4,
    ),
    # Ono et al., arXiv:2110.13544v2 table II.
    "nm578": (
        "ono",
        ["1358484476.2", "2268486592.6", "992714586.6", "946921774.9"],
        ["2.2", "1.9", "2.1", "2.9"],
    ),
    # Ishiyama et al., arXiv:2505.04154v2 fig. 3d.
    "nm431": (
        "ref174",
        ["-4564600618.9", "-2810665685.1", "-1180617657.6", "1115770095.3"],
        ["6.7", "8.0", "5.2", "5.8"],
    ),
    # Ishiyama et al., arXiv:2601.08487v2 table I.
    "nm507": (
        "ref174",
        ["3677546251.3", "2300235711.8", "1006735627.8", "-960303320.6"],
        ["6.8", "5.7", "4.9", "7.0"],
    ),
}
# arXiv:2505.04154v2 extended data table I. Units 10^3 THz.
LIGHT = {"mass": "0", "nm411": "40.545", "nm467": "-293.02", "nm578": "-42.333", "nm431": "-206.53"}
FRAMES = {
    "ref174": [[1, 0, 0, 0], [-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, 0, -1]],
    "ref172": [[1, 0, 0, 0], [-1, 1, 0, 0], [0, 0, -1, 1], [0, 0, 0, -1]],
    "ono": [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0], [0, 0, 0, 1]],
}


def data(count=5, scale=1):
    def ratio(x):
        err = Q(scale) * Q(4, 10**12)
        a, b = [10**12 * (1 / (Q(x) + q) - 1) for q in (err, -err)]
        return [str((a + b) / 2), str((b - a) / 2)]

    raw = {"mass": ["ref172", [ratio(x) for x in MASS]]}
    for key, (frame, values, errors) in list(LINES.items())[:count]:
        raw[key] = [frame, [[v, str(Q(e) * scale)] for v, e in zip(values, errors, strict=True)]]
    return {
        "axes": ["a", "b", "c", "d"],
        "rows": raw,
        "frames": {name: [list(map(str, x)) for x in frame] for name, frame in FRAMES.items()},
    }


# Same extended table, at central values. These patterns are shape controls.
FIELD = {"mass": "0", "nm411": "-17.0", "nm467": "38.4", "nm578": "-10.4", "nm431": "19.3"}
QUAD = {"mass": "0", "nm411": "48.6", "nm467": "-109", "nm578": "29.9", "nm431": "-54.5"}

FILES = {
    "2403.07792v2": "5126101eed31aaf2d5fa3cc98310f76870ad20212da311a2ec568373ad7477d3",
    "2110.13544v2": "a2565d69feea976bbaa04b3993295c25347041f62dd835120de5846654247330",
    "2505.04154v2": "b61c5c05a03b8fc49542f386d36295246b00a8e014cc5913ea85f8eba26deb09",
    "2601.08487v2": "824870ee245fb43490b09a6a22e3976de5448bd964df834388a5760a5c24322a",
}


def verify_sources(folder):
    import hashlib
    import subprocess

    def page(key, n):
        path = folder / (key + ".pdf")
        if hashlib.sha256(path.read_bytes()).hexdigest() != FILES[key]:
            raise ValueError(f"Проверьте версию {path}")
        raw = subprocess.check_output(
            ["pdftotext", "-layout", "-f", str(n), "-l", str(n), str(path), "-"],
            stderr=subprocess.PIPE,
        )
        return ["".join(s.split()).replace("−", "-") for s in raw.decode().splitlines()]

    a = page("2403.07792v2", 3)
    b = page("2110.13544v2", 8)
    c = page("2505.04154v2", 5)
    d = page("2601.08487v2", 3)
    e = page("2505.04154v2", 23)

    def present(lines, *values):
        if not any(all(s in ln for s in values) for ln in lines):
            raise ValueError(f"Не найдены {values}")

    for i, k in enumerate((168, 170, 174, 176)):
        present(a, str(k), MASS[i] + "(4)")
    for name, lines in (("nm411", a), ("nm467", a), ("nm578", b), ("nm431", c), ("nm507", d)):
        frame, vals, errs = LINES[name]
        pairs = {
            "identity": [(168, 170), (170, 172), (172, 174), (174, 176)],
            "ref174": [(168, 174), (170, 174), (172, 174), (176, 174)],
            "ono": [(168, 170), (170, 174), (172, 174), (174, 176)],
        }[frame]
        for (u, v), val, err in zip(pairs, vals, errs, strict=True):
            pair = str(u) if frame == "identity" else f"({u},{v})"
            suffix = "tot" if frame == "ono" or name == "nm431" else ""
            present(lines, pair, val, f"({err})" + suffix)
    for key in list(LIGHT)[1:]:
        present(e, key[2:], FIELD[key], QUAD[key], LIGHT[key])
    print("SOURCE_TABLES_CHECKED")


def forecast():
    spec = data(4)
    spec.update(effects={"light": LIGHT, "field": FIELD, "quadratic": QUAD}, terms=1)
    answer = spec["rows"]["nm431"][1][0]
    spec["rows"]["nm431"][1][0] = "?"
    return spec, {"reading": answer}


def sensitivity(scale=1):
    return data(4, scale) | {"effects": {"light": LIGHT}, "always": ["light"], "anchor": "light"}


def infer(width):
    raw = {k: [v, str(abs(Q(v)) * width / 100)] for k, v in (LIGHT | {"nm507": "0"}).items()}
    return data() | {
        "effects": {"light": raw},
        "anchor": "light",
        "local": ["nm507"],
        "always": ["light", "on_nm507"],
        "target": "on_nm507",
    }


def synthetic():
    sensors = [f"s{i}" for i in range(1, 6)]
    x = [1, 2, 3, 4, 5]
    q = [1, 2, 3, 4, 2]
    features = {
        name: dict(zip(sensors, map(str, values), strict=True))
        for name, values in (("q", q), ("v", x))
    }
    raw = {
        "axes": ["a", "b", "c"],
        "generate": {"degree": 2, "features": features},
        "terms": 1,
        "rows": {},
    }
    for name, v, z, t, u in zip(sensors, x, q, [1, 4, -1, 3, 5], [3, 2, -2, 4, -2], strict=True):
        y = v * z
        vals = [t + 2 * u + y, 2 * t - u - y, 3 * t + u + 2 * y]
        raw["rows"][name] = ["identity", [[str(a), "1/100"] for a in vals]]
    answer = raw["rows"]["s5"][1][-1]
    raw["rows"]["s5"][1][-1] = "?"
    return raw, {"reading": answer}


def inputs():
    before, after = forecast()
    control, reading = synthetic()
    first = data(3)
    light = {k: v for k, v in LIGHT.items() if k in first["rows"]}
    first.update(effects={"light": light}, always=["light"], profile=["-2"] * 4, target="light")
    return {
        "control": control,
        "read": reading,
        "rank": data(),
        "sparse": data() | {"local": list(LINES), "terms": 3},
        "wide": data(5, 3) | {"local": list(LINES), "terms": 3},
        "coupling": first,
        "forecast": before,
        "open": after,
        "threshold": sensitivity(),
        "infer": infer(4),
    }


def write(folder):
    import json

    folder.mkdir(exist_ok=True, parents=True)

    def dump(spec, path=""):
        heads = []
        tables = []
        for key, v in spec.items():
            if isinstance(v, dict):
                table = path + "." + key if path else key
                tables.append(f"[{table}]\n" + dump(v, table))
            else:
                heads.append(f"{key} = " + json.dumps(v))
        return "\n\n".join(s for s in ["\n".join(heads), *tables] if s)

    for name, item in inputs().items():
        (folder / f"{name}.toml").write_text(dump(item) + "\n")


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser()
    parser.add_argument("--pdf", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.pdf:
        verify_sources(args.pdf)
    if args.write:
        write(args.write)
