"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import assay_lean, lab, workflow
from physics_cas.assay_data import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .assay_audit import audit
from .assay_inputs import EXPECTED, FLOW, inputs, load, recipe
from .assay_transfer import transfer

PROOFS = ["demo", "touch", "wide", "noBe", "three", "fixed", "fixedWide", "joint", "direct", "null"]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and models.keys() == results.keys())
    check(all(t == load(k) for k, t in models.items()))
    check(all(results[k]["status"] == v for k, v in EXPECTED.items()))
    check(results["coulomb"]["pairs"][0]["pair"] == ["Be", "V"])
    check(results["ten"]["pairs"][0]["pair"] == ["Al", "V"])
    check(results["area"]["separated"] == 1)
    wide = results["wide"]
    check(Q(wide["designs"]["sign"]["value"]) > Q("0.002874"))
    check(Q(wide["designs"]["gap"]["noise"]) < Q("0.002876"))
    check(Q(wide["rounded"][2]["margin"]) > Q("0.00275"))
    check(Q(wide["rounded"][2]["mass_tolerance"]) > Q("0.000383"))
    check(Q("0.0000043658") < Q(wide["designs"]["raw"]["bias"]["radius"]) < Q("0.000004366"))
    check(results["three"]["pairs"] == wide["pairs"])
    check(results["joint"]["possible"] == results["flip"]["possible"] == ["left"])
    check(results["one"]["possible"] == results["second"]["possible"] == ["left", "right"])
    metadata = audit(results)
    earlier = transfer(results)
    return metadata | {"transfer": earlier}


def run(folder, lean=False):
    from .assay_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "assay.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "materials.svg", figure(results, metadata))
    for k, v in results.items():
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = assay_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=assay_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
