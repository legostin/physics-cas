"""Survey, three-row obstruction, reproducible controls and direct Lean claims."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import index, index_lean, lab, workflow
from physics_cas.drive_search import serialize
from physics_cas.index_audit import check_report
from physics_cas.index_fit import solve
from physics_cas.index_models import check, read
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM, Proof

from .index_inputs import ROOT, catalog, examples, galaxy, properties
from .universal_inputs import sine

LEAN = ("shared", "gap", "upper", "ic", "survey")
RHO = Q(5, 4)
EX = ROOT / "examples/index"


def scan(folder):
    props = properties()
    groups = catalog()
    check(set(props) == set(groups))
    counts = {}
    study = []
    proof = Proof()
    for rho in (Q(1), Q("1.08"), RHO):
        count = {}
        for selection in ("fixed", "box", "free", "axis", "outer", "both", "quality"):
            mode = selection if selection in ("box", "fixed") else "free"
            total = points = 0
            excluded = {"monotone": [], "transition": []}
            for name, (a, b, rows) in groups.items():
                _, _, angle, _, rd, quality = map(Q, props[name][:6])
                if selection in ("axis", "both", "quality") and angle >= 80:
                    continue
                if selection == "quality" and quality != 1:
                    continue
                if selection in ("outer", "both"):
                    rows = [r for r in rows if r[0] >= rd]
                if len(rows) < 5:
                    continue
                total += 1
                points += len(rows)
                p = read(galaxy((a, b, rows), mode=mode, margin=rho))
                primary = rho == RHO and selection == "free"
                entry = {"name": name, "features": list(p.features)}
                for shape, bad in excluded.items():
                    result = solve(p, p.features, shape, p.train)
                    if result["status"] == "excluded":
                        bad.append(name)
                    if primary:
                        from physics_cas.index_audit import verify as verify_fit

                        verify_fit(p, p.features, shape, p.train, result)
                        entry[shape] = result
                        if result["status"] == "excluded":
                            index_lean.exclusion(
                                proof,
                                p,
                                {"shape": shape, "support": p.features},
                                p.train,
                                result["conflict"],
                            )
                        if shape == "monotone":
                            entry["threshold"] = index.threshold(p, p.features, p.train, result)
                if primary:
                    study.append(json.dumps(entry, sort_keys=True, separators=(",", ":")))
            check(set(excluded["monotone"]) <= set(excluded["transition"]))
            count[selection] = {"systems": total, "rows": points, "excluded": excluded}
        counts[str(rho)] = count
    check(counts["5/4"]["both"]["excluded"] == {"monotone": [], "transition": ["D631-7", "DDO168"]})
    lab.write_file(folder / "survey.jsonl", "\n".join(study) + "\n")
    lab.write_file(folder / "survey.lean", index_lean.finish(proof))
    lab.write_file(folder / "sensitivity.json", lab.encode(counts))


def bounds(reports):
    def result(key):
        return next(iter(reports[key]["models"].values()))

    scan = result("gap")["training_minimum"]
    floor = Q(scan["excluded_through"])
    upper = Q(scan["upper"])
    cuts = scan["obstruction"]["conflict"]
    faces = {tuple(c["source"]): list(map(Q, c["row"])) for c in cuts}
    v = faces["pair", "r98", "r94"]
    w = faces["pair", "@r98", "@r35"]
    multiplier = -w[3] / v[3]
    check(multiplier > 0 and w[6] < 0)
    coefs = [(y + multiplier * x) / w[6] for x, y in zip(v, w, strict=True)]
    check(
        coefs[1] > 0 > coefs[2] and coefs[3] == 0 and min(coefs[4:6]) > 0 and coefs[6:] == [1, -1]
    )
    minimum = coefs[0] + Q("0.3") * coefs[1] + Q("0.8") * coefs[2]
    check(floor < minimum <= upper)
    spec = reports["upper"]["input"]
    point = result("upper")["training_formula"]
    check(Q(point["weights"]["extraB"]) == upper and Q(point["weights"]["extraA"]) == 0)
    gains = {}
    for name, g, sign in (("D631-7", "A", -1), ("DDO168", "B", 1)):
        d, err, i, j = map(Q, properties()[name][:4])
        low, high = sine(i)
        distance = d + sign * err
        l = d / distance * (high / sine(i + j)[0]) ** 2
        u = d / distance * (low / sine(i - j)[1]) ** 2
        gamma = Q(spec["calibration"][g])
        check(l <= gamma <= u and gamma**2 == Q(point["gains_squared"][g]))
        gains[g] = {"distance": str(distance), "gain": str(gamma), "inner": list(map(str, (l, u)))}
    for key in ("outer", "independent", "constant"):
        check(result(key)["training"]["status"] == "witness")
    check(result("shared")["training"]["status"] == "excluded")
    return {
        "linear_bound": list(map(str, coefs)),
        "elimination_factor": str(multiplier),
        "excluded_through": str(floor),
        "outer_lower": str(minimum),
        "attained": str(upper),
        "gains": gains,
        "curve": point,
    }


def generate(folder, lean):
    specs = examples()
    reports = {}
    for name, spec in specs.items():
        check((EX / (name + ".toml")).read_text() == serialize(spec))
        if name == "open":
            continue
        reports[name] = index.study(spec)
    reports["revealed"] = index.observe(reports["trial"], specs["open"])
    for k, r in reports.items():
        check_report(r)
        lab.write_file(folder / (k + ".json"), lab.encode(r))
        if k in LEAN:
            lab.write_file(folder / (k + ".lean"), index_lean.certificate(r))
    lab.write_file(folder / "bounds.json", lab.encode(bounds(reports)))
    scan(folder)
    flow = workflow.run(ROOT / "examples/workflow/index.toml")
    check(flow["results"]["curves"] == reports["revealed"])
    lab.write_file(folder / "index.json", lab.encode(flow))
    if lean:
        for k in LEAN:
            source = (folder / (k + ".lean")).read_text()
            print(k, verify(source, theorem=THEOREM, also=index_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
