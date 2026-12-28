"""Recheck clock papers and Zenodo releases. Keep original files outside the repository."""

import argparse
import hashlib
import json
import re
import subprocess
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from math import ceil, isqrt
from pathlib import Path
from zipfile import ZipFile

from physics_cas import lab
from physics_cas.holdout_wave import check
from physics_cas.sweep_basis import parse
from physics_cas.sweep_solver import fit

from .holdout_inputs import (
    DAILY,
    FORECAST,
    FROZEN,
    PROTOCOL,
    REFERENCE,
    ROOT,
    frozen,
    mjd,
    observations,
)
from .inputs_toml import write
from .tone_source import HASH, read, select

PDF = {
    "schwarz": "1b08fc0641d518442aa7ffb0df68cbc32f8dcec4dd67eab781a11ce668fbc378",
    "2505.06763": "ec4fbc6cd9daf9339ffd30a64fa6143a9d1e245d0eee70a0243eaa7d639516fa",
    "2604.27963": "40288680230a89d7ba014e2ac3f1a5af8d0d33699e6f4b7e5a682d4cd1dc4676",
    "2608.01916": "7120023d86298f74b86661154a6db58ff8d2e2aa071e133d1035fbe8ee87f0b6",
    "2612.18825": "27cd6359be940063d2665fdf7b53c1cf677cbae6cc1b9c110739f4cbc601fe87",
    "2402.16807": "d5f64d9a0b7bd80d0a52029e451f2b23cdcbb8d2c0241e3975a51c94671d6fb0",
}
ZIPS = {
    "rocit": "6168e24a0c29ce0929e9651460f11ea77f151176e1ba3d0fe3428e1e08bd56bd",
    "march": "1da17551f7a4920d5c1cd3df82d19ff28fc5afbadbd8390810af77393aed4989",
}
SCHWARZ = "https://www.ptb.de/cms/fileadmin/internet/fachabteilungen/abteilung_4/4.3_quantenoptik_und_laengeneinheit/Doktorhuete/2020-2023/Dissertationen/Thesis_Roman_Schwarz.pdf"
ZENODO = {
    "rocit": "https://zenodo.org/api/records/17107693/files/ROCIT%20campaign%20results.zip/content",
    "march": "https://zenodo.org/api/records/16539534/files/March%202023%20campaign%20results.zip/content",
}
# (file, PDF page, measurement id, count of decimal places in R).
PAGES = {
    "2505.06763": {
        6: {
            "rocitSeven": 18,
            "rocitEight": 18,
            "rocitNine": 18,
            **{f"rocit{i}": 17 for i in range(20, 24)},
        }
    },
    "2604.27963": {10: {"marchEight": 18, "marchTen": 18}},
    "2608.01916": {3: {"weighted": 1, **{f"C{i}": 1 for i in range(4)}}},
    "2612.18825": {14: {"laserOne": 18}, 16: {"laserTwo": 18}, 17: {"uncorrected": 19}},
    "2402.16807": {13: {"hausser": 18, "alternative": 18}},
    "schwarz": {160: {"schwarz": 18}},
}


def sources():
    return {
        k + ".pdf": (SCHWARZ if k == "schwarz" else f"https://arxiv.org/pdf/{k}", h)
        for k, h in PDF.items()
    } | {k + ".zip": (ZENODO[k], v) for k, v in ZIPS.items()}


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def controls(path):
    check(sha(ROOT / "research/075-transfer-plan.md") == PROTOCOL)
    f = ROOT / "reports/anchor/forecast.json"
    check(sha(f) == FORECAST)
    models = frozen()["models"]
    for k, m in zip(("long", "decade"), json.loads(f.read_text())["inputs"], strict=True):
        check(models[k] == {n: v for n, v in m.items() if n != "background"})
    readings = [list(map(str, r)) for r in select(read(path), multiple=1)]
    check(len(readings) == 94)
    for k in ("affine", "constant"):
        m = models[k]
        series = parse(
            {
                "reference": m["reference"],
                "drift": k == "affine",
                "centroid": False,
                "grid": [100, 1600, 180],
                "jitter": "0.05",
                "readings": readings,
            }
        )
        out = fit(series, [series.wave(r, Q(0)) for r in series.rows], silent=True)
        check(out["law"]["affine"] == [m["offset"], m["drift"]])


def entries():
    data = observations()
    rows = {
        n: r
        for key, b in data.items()
        if key != "alternative"
        for group in b["series"].values()
        for n, r in group.items()
    }
    rows["alternative"] = data["alternative"]["series"]["PTB_E3_Sr3_old"]["rocitEight"]
    return rows


def check_papers(path, rows):
    seen = set()
    for key, pages in PAGES.items():
        raw = (
            subprocess.check_output(["pdftotext", "-layout", str(path / (key + ".pdf")), "-"])
            .decode()
            .split("\f")
        )
        for page, keys in pages.items():
            body = "".join(raw[page - 1].split())
            for name, digits in keys.items():
                l, h, y, u, pad = map(Q, rows[name])
                check(name not in seen)
                seen.add(name)
                if digits == 1:
                    exp = f"{D(y.numerator) / D(y.denominator):.1f}({D(u.numerator) / D(u.denominator):.1f})"
                    if name.startswith("C"):
                        check(f"{name}{l}–{h - 1}" in body)
                    check(pad == Q(1, 20))
                else:
                    size = Q(10) ** (18 - digits)
                    check(pad * 2 == size and (y / size).denominator == (u / size).denominator == 1)
                    ratio = (REFERENCE * 10**18 + y) / size
                    check(ratio.denominator == 1)
                    s = str(ratio)
                    exp = f"{s[0]}.{s[1:]}({u / size})"
                check(exp in body, f"{key}, {page}, {name}, {exp}")
    check(rows.keys() == seen)


# ADEV at 1 s and Birge factors from the published figures. RRS allowance is
# the sum of tabulated site terms even for local ratios, an explicit widening.
# Root folders for uncalibrated NPL/Sr3 have no published central value or total error.
PAIRS = {
    "rocit": {
        "NPL-Yb+(E3)-NPL-Sr1": ("rocitSeven", "NPLlocal", 6360, "1.05", "5.2"),
        "PTB_Yb_CombKnoten-PTB_Sr3_CombKnoten": ("rocitEight", "PTBlocal", 1090, "1.90", "4.8"),
        "PTB_Yb_CombKnoten-SYRTE_Sr2": ("rocitNine", "PTBtoSYRTE", 2210, "5.33", "5.4"),
    },
    "march": {
        "NPL_YbE3-NPL_Sr1": ("marchEight", "NPLlocal", 3260, "1.09", "5.2"),
        "PTB_Yb_CombKnoten-NPL_Sr1": ("marchTen", "PTBtoNPL", 1090, "2.15", "5.1"),
        "PTB_Yb_CombKnoten-PTB_Sr3_CombKnoten": ("uncorrected", "PTBlocal", 1020, "1.97", "4.8"),
        "NPL_YbE3-PTB_Sr3_CombKnoten": None,
    },
}


def day(z, filename):
    epoch = mjd(filename.split("/")[-1][:10])
    n = 0
    x = sa = sb = D(0)
    first = last = None
    for raw in z.open(filename):
        if raw.startswith(b"#") or not raw.strip():
            continue
        t, y, valid, u, v, *_ = raw.split()
        if not int(valid):
            continue
        t = D(t.decode())
        if first is None:
            first = t
        check(epoch <= t <= epoch + 1 and (last is None or last < t))
        last = t
        x += D(y.decode())
        sa += D(u.decode())
        sb += D(v.decode())
        n += 1
    if not n:
        return None
    return epoch, first, last, n, Q(x), Q(sa + sb)


def up(x):
    return Q(ceil(x * 10**6), 10**6)


def root(x):
    return Q(1 + isqrt((x.numerator * 10**12 - 1) // x.denominator), 10**6) if x else Q(0)


def reduce_pair(z, key, directory, obs):
    prefix = directory + "/"
    pairs = PAIRS[key]
    files = sorted(s for s in z.namelist() if s.startswith(prefix) and s.endswith(".dat"))
    if not pairs[directory]:
        return None, None, {"omitted": "no_published_total", "files": len(files)}
    name, group, adev, printed, site = pairs[directory]
    meta = z.read(prefix + directory + ".yml").decode()

    def field(k):
        value = re.search(r"^\s*" + k + r":\s*'?([\d.eE+\-]+)", meta, re.MULTILINE)
        return Q(value[1]) if value else Q(0)

    ref = field("numrhoBA") / field("denrhoBA")
    sign = -1 if key == "rocit" else 1
    correction = sign * (field("grsB") - field("grsA"))
    with localcontext() as ctx:
        ctx.prec = 64
        days = [d for f in files if (d := day(z, f))]
    n = sum(d[3] for d in days)
    mean = sum(d[4] for d in days) / n

    def y(x):
        return 10**18 * (ref * (1 + x + correction) - REFERENCE)

    l, h, value, _, pad = map(Q, obs[name])
    check(l <= days[0][1] and days[-1][2] <= h and abs(y(mean) - value) <= pad, name)
    # UTC files, not necessarily the authors' bins. Keep a larger observed scatter.
    scatter = sum((x / m - mean) ** 2 * m for _, _, _, m, x, _ in days) * 10**36 / (len(days) - 1)
    noise = max(root(scatter), Q(adev) * max(1, Q(printed)))
    rows = {}
    for epoch, _, _, m, x, s in days:
        # Add the two known systematic columns, local/site terms and estimated
        # statistical instability. Round values to .001 and widths outwards.
        stat = root(noise**2 / m)
        width = up(ref * (s * 10**18 / m + Q(site) + stat))
        rows["d" + str(epoch)] = [
            epoch,
            epoch + 1,
            str(Q(round(y(x / m) * 1000), 1000)),
            str(width),
            "0.0005",
        ]
    check(len(rows) == len(days))
    summary = {
        "name": name,
        "valid_seconds": n,
        "days": len(rows),
        "files": len(files),
        "first": str(days[0][1]),
        "last": str(days[-1][2]),
        "mean": str(y(mean)),
        "reference": str(ref),
        "correction": str(correction),
        "adev_1s": adev,
        "birge": printed,
        "noise_upper": str(noise),
        "site": site,
    }
    return group, rows, summary


def load(path, ptb):
    for f, (_, digest) in sources().items():
        check(sha(path / f) == digest, "SHA-256 " + f)
    controls(ptb)
    obs = entries()
    check_papers(path, obs)
    report = {
        "frozen": FROZEN,
        "rules": PROTOCOL,
        "forecast": FORECAST,
        "ptb": HASH,
        "files": {f: {"source": s, "sha256": d} for f, (s, d) in sources().items()},
        "archives": {},
    }
    tables = {k: {"series": {}} for k in DAILY}
    for key, fields in PAIRS.items():
        audit = {}
        with ZipFile(path / (key + ".zip")) as z:
            names = {
                s.split("/")[0]
                for s in z.namelist()
                if s.endswith(".yml") and "Yb" in s and "Sr" in s and "INRIM" not in s
            }
            check(names == fields.keys())
            for directory in sorted(names):
                group, rows, info = reduce_pair(z, key, directory, obs)
                audit[directory] = info
                if group:
                    table = "daily" if group in ("NPLlocal", "PTBtoNPL") else "faults"
                    series = tables[table]["series"].setdefault(group, {})
                    check(not (rows.keys() & series.keys()))
                    series.update(rows)
        report["archives"][key] = audit
    return tables, report


def verify(path, ptb, folder):
    tables, report = load(path, ptb)
    write(folder, tables)
    lab.write_file(folder / "source.json", lab.encode(report))
    for k in tables:
        check(
            (ROOT / f"examples/holdout/{k}.toml").read_bytes()
            == (folder / (k + ".toml")).read_bytes(),
            k,
        )
    check(
        (ROOT / "reports/holdout/source.json").read_bytes() == (folder / "source.json").read_bytes()
    )
    print("SOURCES_REPRODUCED")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("path", type=Path)
    p.add_argument("ptb", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    verify(args.path, args.ptb, args.output)
