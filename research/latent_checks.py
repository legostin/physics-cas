"""Study 060. Compare the LP certificates to the entire box of determinant values."""

import argparse
import itertools
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, latent, latent_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .latent_corners import require, sparse, threshold
from .latent_inputs import FILES, LINES, infer, inputs, sensitivity

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("rank", "threshold", "strength", "opened", "infer")


def contrasts(results):
    determinant = threshold()
    require(determinant["radius"] == results["threshold"]["radius"])
    before = results["forecast"]
    trial = next(t for t in before["trials"] if t["effects"] == ["light"])
    require(trial["ranges"] == [determinant["forecast"]])
    possible = {str(k): sparse(k) for k in (1, 2, 3)}
    require(possible == {"1": [], "2": [], "3": [["nm467", "nm507", "nm578"]]})
    require(len(results["sparse"]["minimal"]) == 10)
    excluded = {"on_" + v for v in set(LINES) - set(possible["3"][0])}
    require(results["wide"]["minimal"] == [sorted(excluded)])
    # At each threshold, convert the unnormalized direction to the actual
    # neutron-number profile (-2,-2,-2,-2), retaining the measured mass row.
    frontier = []
    for k in [0, 1, 2, 3, 4, 5, 10, 14, 15, 16, 17]:
        r = results["threshold"] if k == 1 else latent.study(sensitivity(k))
        m = r["trials"][0]["model"]
        inv = -2 * sum(map(Q, m["normal"]))
        require(inv)
        frontier.append({"scale": k, "radius": r["radius"], "coefficient": str(1 / inv)})
    require(all(Q(a["radius"]) > Q(b["radius"]) for a, b in itertools.pairwise(frontier)))
    require(frontier[-1]["radius"] == "0")
    # This sign persists along each interpolation segment. The ratio ranges
    # therefore remain attainable for a fixed neutron profile, not just a free one.
    ratios = {}
    for width in (3, 4, 5):
        r = results["infer"] if width == 4 else latent.study(infer(width))
        data = []
        for t in r["trials"][0]["proof"]["leaves"]:
            if "range" in t:
                v = [-2 * sum(map(Q, b["point"][:4])) for b in t["bounds"]]
                require(v[0] * v[1] > 0)
                data.append({"range": t["range"], "inverse": list(map(str, v))})
        require(bool(data) == (width >= 4))
        ratios[str(width)] = {"segments": data, "union": r.get("ranges", [])}
    return {
        "source_sha256": FILES,
        "corner_check": determinant,
        "singular_triples": possible,
        "sensitivity": frontier,
        "required_507": ratios,
    }


def generate(folder, lean):
    for name, raw in inputs().items():
        require(tomllib.loads((ROOT / f"examples/latent/{name}.toml").read_text()) == raw)
    flow = workflow.run(ROOT / "examples/workflow/latent.toml")
    lab.write_file(folder / "latent.json", lab.encode(flow))
    results = flow["results"]
    for name, item in results.items():
        lab.write_file(folder / (name + ".json"), lab.encode(item))
    lab.write_file(folder / "controls.json", lab.encode(contrasts(results)))
    for name in LEAN:
        src = latent_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=latent_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    generate(args.folder, args.verify)
