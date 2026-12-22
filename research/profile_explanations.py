"""Extract and replay small standalone exclusion problems from the survey."""

import argparse
import json
from collections import Counter
from pathlib import Path

from physics_cas import lab, profile
from physics_cas.profile_models import check, read
from physics_cas.profile_search import model

from .profile_inputs import catalog, galaxy


def extract(path):
    groups = catalog()
    summary = json.loads((path / "summary.json").read_text())
    results = {}
    for line in (path / "survey.jsonl").read_text().splitlines():
        ((name, record),) = json.loads(line).items()
        if name not in summary["pass3_fail2"]:
            continue
        spec = galaxy(groups[name], shape=[2])
        saved = record["free"]["2"]
        # Rebuild full details from the compact proof, with no new search.
        fit = model(read(spec), 2, saved)
        reduced = profile.isolate({"input": spec, "models": {"2": fit}}, 2)
        result = profile.audit(reduced)["models"]["2"]["train"]
        rows = reduced["input"]["data"]
        check(result["value"] == saved["train"]["value"])
        results[name] = {
            "rows": [r[0] for r in rows],
            "extra": result["value"],
            "proof": result["proof"],
        }
    check(sorted(results) == summary["pass3_fail2"])
    counts = Counter(len(x["rows"]) for x in results.values())
    lab.write_file(
        path / "explanations.json", lab.encode({"counts": dict(counts), "cases": results})
    )
    print("EXPLANATIONS", sorted(counts.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("path", type=Path)
    extract(parser.parse_args().path)
