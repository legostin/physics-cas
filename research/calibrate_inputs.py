"""Study 064. Compile isotope masses, abundances and shared nuclear-model errors."""

import argparse
import hashlib
import html
import re
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas.materials import rounded

from .campaign_inputs import write
from .coherence_inputs import CHANNELS, OPTICAL, PDF, design

PAPERS = {k: v for k, v in PDF.items() if not k.startswith("2301.")} | {
    "1007.2790v2": "a83abe8e9f27aced27ffc39f205d14c7366755554435058e578807ec4e205d59"
}
U = Q("931.49410372")
ISOTOPES = {
    "Be": (4, [(9, "9.012183065", "1")]),
    "Al": (13, [(27, "26.98153853", "1")]),
    "Rh": (45, [(103, "102.9054980", "1")]),
    "V": (23, [(50, "49.94715601", "0.00250"), (51, "50.94395704", "0.99750")]),
    "Ti": (
        22,
        [
            (46, "45.95262772", "0.0825"),
            (47, "46.95175879", "0.0744"),
            (48, "47.94794198", "0.7372"),
            (49, "48.94786568", "0.0541"),
            (50, "49.94478689", "0.0518"),
        ],
    ),
    "Pt": (
        78,
        [
            (190, "189.9599297", "0.00012"),
            (192, "191.9610387", "0.00782"),
            (194, "193.9626809", "0.3286"),
            (195, "194.9647917", "0.3378"),
            (196, "195.96495209", "0.2521"),
            (198, "197.9678949", "0.07356"),
        ],
    ),
}


def verify(folder):
    for name, sha in PAPERS.items():
        path = folder / (name.split("v")[0] + ".pdf")
        if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
            raise ValueError(name)
    for key, (z, rows) in ISOTOPES.items():
        raw = (folder / (key + ".html")).read_text()
        found = []
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", raw, re.DOTALL | re.IGNORECASE):
            cells = [
                "".join(html.unescape(re.sub("<[^>]+>", "", c)).split()).split("(")[0]
                for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, re.DOTALL | re.IGNORECASE)
            ]
            if cells[:2] == [str(z), key]:
                found.clear()
                cells = cells[2:]
            if len(cells) >= 3 and cells[0].isdigit() and re.fullmatch("[0-9.]+", cells[1]):
                found.append((int(cells[0]), cells[1], cells[2]))
        if found != rows:
            raise ValueError((key, found))
    print("CALIBRATE_SOURCES_CHECKED")


def isotope(z, a, m, unit):
    r = Q(z, a)
    s = Q(rounded(sp.S.Zero, sp.S.One, sp.Integer(a)))
    c = (z - 1) * r * s
    f = Q(1) if unit else 931 * a / (U * Q(m))
    return {
        "F": f,
        "q": f * (Q(".093") - Q(".036") * s - Q(".020") * (1 - 2 * r) ** 2 - Q(".00014") * c),
        "alpha": f * (-Q(".00014") + Q(".00082") * r + Q(".00077") * c),
        "electron": f * Q(".00055") * r,
        "delta": f * Q(".0017") * (1 - 2 * r),
        "term": -Q(".00014") * c * f,
    }


def mix(items):
    total = sum(w for w, _ in items)
    return {k: sum(w * q[k] for w, q in items) / total for k in items[0][1]}


def materials(unit=False):
    data = {}
    for key, (z, rows) in ISOTOPES.items():
        if sum(Q(y) for _, _, y in rows) != 1:
            raise ValueError(key)
        data[key] = mix([(Q(m) * Q(y), isotope(z, a, m, unit)) for a, m, y in rows])
    data["TA6V"] = mix([(90, data["Ti"]), (6, data["Al"]), (4, data["V"])])
    data["PtRh"] = mix([(90, data["Pt"]), (10, data["Rh"])])
    return data


def physics(unit=False, width="0.1"):
    data = materials(unit)
    raw = design()
    new = {"channels": CHANNELS, "budget": 2, "targets": raw["targets"]}
    effects = {}
    for group in ("observations", "probes"):
        rows = {}
        for name, old in raw[group].items():
            if old["source"] != "Sun":
                continue
            a, b = old["pair"]
            coeff = {k: 1000 * (data[a][k] - data[b][k]) for k in data[a]}
            rows[name] = {k: v for k, v in old.items() if k != "pair"} | {
                "response": {k: str(coeff[k]) for k in CHANNELS}
            }
            effects[name] = str(Q(width) * coeff["term"])
        new[group] = rows
    return new, {"modes": {"nuclear": {"driver": {"q": "1"}, "effect": effects}}}


def toy():
    row = {"source": "lab", "response": {"x": "1"}}
    return {
        "table": {
            "channels": ["x"],
            "budget": 1,
            "observations": {"direct": row | {"band": ["2", "2"]}},
            "probes": {"repeat": row | {"error": "0"}, "mirror": row | {"error": "1/10"}},
            "targets": {"signal": row},
        },
        "modes": {
            "gain": {
                "driver": {"x": "1"},
                "effect": {"direct": "1/2", "mirror": "-1/2", "repeat": "1/2"},
            }
        },
    }


def subset(table, modes, names, reference=False):
    probes = {k: table["probes"][k] for k in names}
    if reference:
        for k, x in [
            ("electron", {"electron": "1"}),
            ("delta", {"delta": "1"}),
            ("quark", {"q": "1"}),
            ("mixed", {"alpha": "1", "q": "1"}),
        ]:
            probes[k] = {"source": "Sun", "response": x, "error": "210", "cost": 3}
    mode = modes["modes"]["nuclear"]
    effects = {k: v for k, v in mode["effect"].items() if k in names or k in table["observations"]}
    return {
        "table": table | {"probes": probes, "budget": len(names) + (3 if reference else 0)},
        "modes": {"nuclear": mode | {"effect": effects}},
    }


def inputs():
    table, modes = physics()
    pair = ["Al_PtRh", "Ti_TA6V"]
    cap = {"bounds": {"q": ["-10000", "10000"]}}
    return {
        "toy": toy(),
        "mirror": {"readings": {"mirror": ["1.9", "2.1"]}},
        "test": {"tested": {"signal": ["2.1", "2.1"]}},
        "known": {"modes": {}},
        "prior": modes | cap,
        "focused": subset(table, modes, ["Al_TA6V", "TA6V_PtRh"]) | cap,
        "anchor": subset(table, modes, pair, True),
        "mock": {"readings": {k: ["-210", "210"] for k in pair}},
        "mass": table,
        "uncertain": modes,
        "unit": {"table": physics(True)[0]},
        "clock": {"tested": {"optical": OPTICAL}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.write:
        args.write.mkdir(exist_ok=True, parents=True)
        write(args.write, inputs)
        (args.write / "known.toml").write_text("[modes]\n")
    if args.sources:
        verify(args.sources)
