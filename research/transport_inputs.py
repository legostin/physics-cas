"""Study 035 inputs. Read the original orbit channels, rather than projected effects."""

import tomllib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.transport_models import check

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/transport"

# DESI DR2 Results II, Table IV. zeff, DM/rd, error, DH/rd, error, correlation.
BAO = """lrg1 0.510 13.588 0.167 21.863 0.425 -0.459
lrg2 0.706 17.351 0.177 19.455 0.330 -0.404
joint 0.934 21.576 0.152 17.641 0.193 -0.416
elg2 1.321 27.601 0.318 14.176 0.221 -0.434
qso 1.484 30.512 0.760 12.817 0.516 -0.500
lya 2.330 38.988 0.531 8.632 0.101 -0.431"""


def bao(degree=5, *, factor=Q(1), ellipse=True, omit=None):
    names = [f"p{i}" for i in range(degree + 1)]
    force = "+".join(f"{i}*p{i}*t^{i - 1}" for i in range(1, degree + 1)) or "0"
    spec = {
        "parameters": names,
        "flow": [["V", "p0", force], ["M", "0", "V"]],
        "channels": {"distance": "M", "radial": "V"},
        "data": [],
        "tests": [],
    }
    rho = {}
    for line in BAO.splitlines():
        tag, t, d, u, h, v, r = line.split()
        for label, ch, y, width in (("D", "distance", d, u), ("H", "radial", h, v)):
            where = "tests" if label == omit else "data"
            spec[where].append([label + tag, ch, t, y, str(Q(width) * factor)])
        rho["D" + tag] = r
    if not omit:
        spec["moments"] = {"value": "distance", "rate": "radial", "k": "1", "radius": "2"}
        if ellipse:
            spec["moments"]["rho"] = rho
    return spec


def orbits(*, broken=False, blind=False, screen="5/3", factor=Q(1)):
    # V=H', K is H/A. T/(1+k t) is the excess of C_B over C_A=H.
    spec = {
        "parameters": ["k0", "m", "q", "j", "a", "b", "c", "d"],
        "flow": [
            ["V", "-2*m", "2*q+6*j*t"],
            ["H", "1", "V"],
            ["K", "k0", "0"],
            ["T", "0", "a+2*b*t+3*c*t^2+4*d*t^3"],
        ],
        "channels": {
            "a": "12/100*K-t^2*H-8/100*H",
            "b": f"17/100*K-t^2*H-9/100*(H+T/(1+({screen})*t))",
            "low": "12/100*K-t^2*H",
            "wide": "30/100*K-t^2*H",
        },
        "data": [],
        "tests": [],
    }
    source = tomllib.loads((ROOT / "examples/profile/scalar.toml").read_text())
    for block in ("data", "tests"):
        for tag, x, item, *_ in source[block]:
            t = sum(map(Q, x)) / 2
            for name, _, _, y, w in item["local"]["data"][:4]:
                check(name in spec["channels"])
                if broken and tag == "u5":
                    e = {"a": 12, "b": 17, "low": 12, "wide": 30}[name]
                    y = str(Q(y) + Q(e, 100) * Q(1, 200))
                if blind and block == "tests":
                    y = "?"
                spec[block].append([tag + name, name, str(t), y, str(factor * Q(w))])
    return spec


def cases():
    return {
        "orbits": orbits(),
        "hidden": orbits(blind=True),
        "broken": orbits(broken=True),
        "sharp": orbits(factor=Q(1, 100)),
        "unscreened": orbits(screen="0"),
        "bao": bao(),
        "radial": bao(omit="D"),
        "transverse": bao(omit="H"),
        "wide": bao(factor=Q(2)) | {"moments": {"value": "distance", "rate": "radial", "k": "1"}},
    }


def rebuild(write=False):
    from .profile_inputs import serialize

    for label, model in cases().items():
        path = EXAMPLES / f"{label}.toml"
        source = (
            "DESI DR2 Results II, Table IV. DM/rd and DH/rd."
            if model["parameters"][0] == "p0"
            else "Synthetic orbit channels of Study 034, evaluated at the nominal coordinate."
        )
        content = serialize(model, source).replace(
            "research.profile_examples", "research.transport_inputs"
        )
        if write:
            path.write_text(content)
        check(path.read_text() == content and tomllib.loads(content) == model)


def check_pdf(path):
    import hashlib
    import subprocess

    check(
        hashlib.sha256(path.read_bytes()).hexdigest()
        == "3e814f60a1a97f307f40b831c2a633287168a4b27579c73fdd9a1ff165964f7b"
    )
    text = subprocess.check_output(["pdftotext", "-layout", str(path), "-"], text=True)
    table = text.replace("−", "-").replace(chr(5), " ").replace("±", " ")
    for name, line in zip(
        ("LRG1", "LRG2", "LRG3+ELG1", "ELG2", "QSO", "Lya"), BAO.splitlines(), strict=True
    ):
        _, t, *expected = line.split()
        check(
            any(
                len(row) > 10 and row[:2] == [name, t] and row[-5:] == expected
                for row in (r.split() for r in table.splitlines())
            ),
            name,
        )
    print("DESI_TABLE_IV_CHECKED")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--pdf", type=Path)
    args = parser.parse_args()
    if args.pdf:
        check_pdf(args.pdf)
    rebuild(args.write)
