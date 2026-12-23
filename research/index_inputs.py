"""Recover accelerations from the study 034 archive of SPARC 2016 rows."""

from fractions import Fraction as Q

from .profile_inputs import catalog
from .universal_inputs import ROOT


def galaxy(group, *, mode="free", margin=1, extra=(), hidden=False):
    rows = group[2]
    names = ["gas", "disk", "bulge"]
    if not any(r[-1] for r in rows):
        names.pop()
    spec = {"features": names + list(extra), "train": []}
    if mode != "free":
        bounds = {
            "fixed": {"disk": "1/2", "bulge": "7/10"},
            "box": {"disk": ["3/10", "4/5"], "bulge": ["1/2", "1"]},
        }[mode]
        spec["ratios"] = {k: bounds[k] for k in names[1:]}
    if extra:
        spec["optional"] = list(extra)
    for i, (r, label, l, h, _, *sources) in enumerate(rows):
        components = [x / r**2 for x in sources[: len(names)]]
        components.extend({"core": r, "flat": 1 / r, "point": 1 / r**2}[k] for k in extra)
        y = [str(l / r**2 / margin), str(h / r**2 * margin)]
        entry = [label, "curve", *map(str, components), y]
        if hidden and i % 2:
            spec.setdefault("probes", []).append(entry[:-1] + [["1/1000000", "100000000"]])
            spec.setdefault("opened", {})[label] = y
        else:
            spec["train"].append(entry)
    return spec


def properties():
    return {
        k: vals
        for k, *vals in (
            line.split() for line in (ROOT / "research/data/index.txt").read_text().splitlines()[1:]
        )
    }


def transfer(*, outer=False, three=False, independent=False, flat=False, margin=Q(5, 4)):
    # Common acceleration term proportional to physical radius. The
    # separate reciprocal tails absorb all per-galaxy distance factors.
    data = catalog()
    spec = {
        "features": ["gas", "diskA", "diskB", "core", "tailA", "tailB"],
        "shapes": ["transition"],
        "ratios": {"diskA": ["0.3", "0.8"], "diskB": ["0.3", "0.8"]},
        "train": [],
    }
    if not independent:
        spec["calibration"] = {}
    props = properties()
    for name, group in (("D631-7", "A"), ("DDO168", "B")):
        d, e, _, _, rd = map(Q, props[name][:5])
        delta = e / d
        a, b, rows = data[name]
        if not independent:
            spec["calibration"][group] = [str(a), str(b)]
        for r, label, l, h, _, gas, disk, bulge in rows:
            if outer and r < rd:
                continue
            if three and label not in ("r35", "r95" if outer else "r94", "r98"):
                continue
            assert not bulge
            t = Q(1) if flat else 1 / r
            da, db = (disk / r**2, 0) if group == "A" else (0, disk / r**2)
            ta, tb = (t, 0) if group == "A" else (0, t)
            spec["train"].append(
                [
                    label,
                    group,
                    str(gas / r**2),
                    str(da),
                    str(db),
                    [str(r * (1 - delta)), str(r * (1 + delta))],
                    str(ta),
                    str(tb),
                    [str(l / r**2 / margin), str(h / r**2 * margin)],
                ]
            )
    return spec


def metadata(local):
    from .universal_inputs import rows

    keep = catalog()
    text = ["# SPARC 2016. D eD i ei Rdisk Q references"]
    for r in rows("SPARC", 98, local):
        if r[0] in keep:
            text.append(" ".join(r[i] for i in (0, 2, 3, 5, 6, 11, 17, *range(18, len(r)))))
    assert len(text) == len(keep) + 1
    return "\n".join(text) + "\n"


def nominal(spec):
    for v in spec["train"]:
        v[5] = str(sum(map(Q, v[5])) / 2)
    if "calibration" in spec:
        spec["calibration"] = {"A": "1", "B": "1"}
    return spec


def edges(spec, *, attain=False):
    for v in spec["train"]:
        v[5] = v[5][int(v[1] == "B")]
    if attain:
        # Move inward by one unit of the directed rounding of the table.
        spec["calibration"] = {
            k: str(Q(v[1]) - Q(1, 10**8) if k == "A" else Q(v[0]) + Q(1, 10**8))
            for k, v in spec["calibration"].items()
        }
    return spec


def offsets(spec):
    spec["features"].extend(["extraA", "extraB"])
    for v in spec["train"]:
        v[-1:-1] = [v[5] if v[1] == g else "0" for g in "AB"]
    return spec


def examples():
    trial = offsets(nominal(transfer()))
    trial["optional"] = ["extraA", "extraB"]
    trial["shapes"] = ["transition", "root", "linear"]
    holdout = trial["train"][1::2]
    trial["train"] = trial["train"][::2]
    trial["probes"] = [v[:-1] + [["1/1000", "10000"]] for v in holdout]
    gap = offsets(edges(transfer()))
    gap["ratios"]["extraB"] = ["0", "32"]
    gap.update(minimize="extraB", rounds=22)
    upper = offsets(edges(transfer(), attain=True))
    # Test the upper endpoint of the outer bisection at the disk bound.
    upper["ratios"].update(extraB="1950191/131072", diskB="4/5")
    return {
        "trial": trial,
        "open": {"opened": {v[0]: v[-1] for v in holdout}},
        "shared": transfer(),
        "gap": gap,
        "upper": upper,
        "outer": edges(transfer(outer=True), attain=True),
        "constant": nominal(transfer(flat=True)),
        "independent": nominal(transfer(independent=True)),
        "ic": galaxy(catalog()["IC4202"], margin=Q(5, 4)) | {"shapes": ["monotone"]},
    }


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    from .profile_inputs import DATA, compile_data

    parser = argparse.ArgumentParser()
    parser.add_argument("--local", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if DATA.read_text() != compile_data(args.local):
        raise ValueError("Изменилась таблица наблюдений 034")
    dest = ROOT / "research/data/index.txt"
    s = metadata(args.local)
    if args.write:
        dest.write_text(s)
    if s != dest.read_text():
        raise ValueError("Изменилась таблица свойств галактик")
    print("SOURCE_MATCH")
