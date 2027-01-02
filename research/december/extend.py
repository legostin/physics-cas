"""Replay Physics CAS questions inspired by the December papers.

Each specification is compiled against the vocabulary of the original
public challenge. Its local proof is allowed to use upstream lemmas that
the challenge does not import. Keep the two import graphs disjoint.
"""

import argparse
import json
import os
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace

from .audit import digest
from .derive import APPLICATIONS, LEMMA, material
from .source import CASES, HERE, prepare, require
from .verify import attest, checked, environment, kernel_version, replay, target_list


@dataclass(frozen=True)
class Extension:
    upstream: str
    theory: str
    spec: str
    proof: str
    name: str
    goal: str
    core: tuple[str, ...] = ()
    helpers: tuple[str, ...] = ()

    @property
    def case(self):
        return CASES[self.upstream]

    def configuration(self):
        return self.case.config | {
            "challenge_module": "Claim" + self.proof,
            "solution_module": self.proof,
            "theorem_names": ["PhysicsCAS.December." + self.name],
        }

    def sources(self):
        """Return ordered module contents on both sides, before building either side."""
        config = self.configuration()
        spec = (HERE / (self.spec + ".lean")).read_bytes()
        body = (HERE / (self.proof + ".lean")).read_bytes()
        problem = (
            f"module\npublic import {self.spec}\n"
            "@[expose] public section\nnamespace PhysicsCAS.December\n"
            f"theorem {self.name} : {self.goal} := by sorry\nend PhysicsCAS.December\n"
        ).encode()
        if self.upstream in APPLICATIONS:
            _, dependency = material(self.case)
            common = {"PhysicsCAS/GrowingTests": LEMMA.read_bytes()}
        else:
            dependency = {
                k: f"module\npublic import {self.case.config[k + '_module']}\n".encode()
                for k in ("challenge", "solution")
            }
            common = {}
        core = {"PhysicsCAS/" + n: (LEMMA.parent / (n + ".lean")).read_bytes() for n in self.core}
        helpers = {n: (HERE / (n + ".lean")).read_bytes() for n in self.helpers}
        return {
            key: {
                **common,
                self.theory: dependency[key],
                **core,
                self.spec: spec,
                **(helpers if key == "solution" else {}),
                config[key + "_module"]: src,
            }
            for key, src in [("challenge", problem), ("solution", body)]
        }


PROJECTS = {
    "curvature": Extension(
        "cosmic",
        "Collapse",
        "CurvatureSpec",
        "CurvatureSampling",
        "universalSampling",
        "CurvatureSampling",
        (
            "PolynomialProbe",
            "CurvatureProbe",
            "ProbeBasis",
            "ProbeTube",
            "ProbeRank",
            "ProbeRays",
            "ProbeSchedule",
            "ProbeMinimal",
            "ProbeLines",
            "ProbeAngles",
            "ProbeSpacing",
            "ProbeMesh",
            "ProbeUniform",
            "ProbeDesign",
            "ProbeFinite",
            "ProbeCover",
            "ProbeAlias",
            "ProbeGreedy",
            "ProbeCycle",
            "ProbeArcs",
            "ProbeCounts",
            "ProbeBudget",
        ),
        ("CurvatureBridge",),
    ),
    "return": Extension(
        "ent",
        "Entropy",
        "ReturnSpec",
        "Retiming",
        "entropyReturn",
        "∃ U : Evolution, PrescribedReturn U ∧ NarrowReturn U",
    ),
    "sight": Extension(
        "focus",
        "Focus",
        "SightSpec",
        "Sight",
        "opticalRecovery",
        "OpticalRecovery",
        ("Vertex", "VertexStable"),
        ("SightRay", "SightArea", "SightStep"),
    ),
}


def metadata(project, sources):
    cfg = project.configuration()
    return {
        "theorem": cfg["theorem_names"][0],
        "question": project.goal,
        "question_origin": "Physics CAS, not an original OpenAI challenge",
        "extension_config_sha256": digest(json.dumps(cfg, sort_keys=True).encode()),
        "module_sha256": {
            side: {name: digest(body) for name, body in modules.items()}
            for side, modules in sources.items()
        },
    }


def export_side(base, folder, env, path, config, names, side, modules, row):
    comp = base / "comparator"
    exe = comp / ".lake/packages/lean4export/.lake/build/bin/lean4export"
    root = config[side + "_module"]
    with tempfile.TemporaryDirectory(dir=base) as temp:
        cwd = Path(temp)
        ctx = env | {"LEAN_PATH": str(cwd) + os.pathsep + path}
        for name, data in modules.items():
            source = cwd / (name + ".lean")
            source.parent.mkdir(exist_ok=True)
            source.write_bytes(data)
            print("Compiling", side, name, flush=True)
            log = checked(["lean", "-o", name + ".olean", name + ".lean"], cwd, ctx)
            if side == "challenge" and name == root:
                require(
                    "declaration uses `sorry`" in log or "declaration uses 'sorry'" in log,
                    "Expected local statement placeholder, got " + log,
                )
            else:
                require(not log.strip(), "Unexpected output " + log)
        (cwd / "CheckAxioms.lean").write_text(f"import {root}\n#print axioms {row['theorem']}\n")
        report = checked(["lean", "CheckAxioms.lean"], cwd, ctx)
        if side == "solution":
            row["axioms"] = attest(report, SimpleNamespace(config=config))
        else:
            require("sorryAx" in report, "Missing local challenge placeholder")
        print("Exporting", root, flush=True)
        dest = folder / (side + ".ndjson")
        partial = dest.with_suffix(".partial")
        with partial.open("wb") as f:
            subprocess.run([exe, root, "--", *names], cwd=cwd, env=ctx, stdout=f, check=True)
        partial.replace(dest)


def run(base, key, env, nanoda):
    project = PROJECTS[key]
    comp = base / "comparator"
    folder = base / ("extension-" + key)
    folder.mkdir(exist_ok=True)
    start = prepare(base, project.case)
    config = project.configuration()
    sources = project.sources()
    record = start | metadata(project, sources) | {"lean": kernel_version(base, env)}
    (folder / "config.json").write_text(json.dumps(config, indent=2))
    names = target_list(comp, folder, SimpleNamespace(config=config), env)
    path = checked(["lake", "env", "printenv", "LEAN_PATH"], base / "light", env).strip()
    require(path and "\n" not in path, "Unexpected search path")
    for side, modules in sources.items():
        export_side(base, folder, env, path, config, names, side, modules, record)
    require(
        project.sources() == sources and prepare(base, project.case) == start,
        "Source changed during export",
    )
    replay(comp, folder, env, nanoda, record)
    data = json.dumps(record, indent=2, sort_keys=True) + "\n"
    (folder / "report.json").write_text(data)
    print(data)


def audit_extension(key, folder, base=None):
    from .audit import audit, validate
    from .verify import describe

    project = PROJECTS[key]
    name = "extension-" + key
    row = json.loads((folder / (name + ".json")).read_text())
    expected = metadata(project, project.sources())
    validate(project.case, row, extension=expected)
    original = audit(project.case, folder)
    for k in (
        "sources_sha256",
        "challenge_sha256",
        "config_sha256",
        "line_feeds",
        "bytes",
        "dependency_revisions",
    ):
        require(row[k] == original[k], "Upstream mismatch between original and extension: " + k)
    if base:
        require(prepare(base, project.case).items() <= row.items(), "Checkout mismatch")
        for side in ("challenge", "solution"):
            found = describe(base / name / (side + ".ndjson"))
            require(found.items() <= row[side].items(), "Extension export changed")
    return row


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name", choices=PROJECTS)
    p.add_argument("--work", type=Path, default=Path("build/december"))
    p.add_argument("--nanoda", default="nanoda_bin")
    p.add_argument("--threads", type=int, default=4)
    args = p.parse_args()
    require(args.threads > 0, "Positive thread count required")
    base = PROJECTS[args.name].case.work(args.work.resolve())
    run(base, args.name, environment(base, args.threads), args.nanoda)


if __name__ == "__main__":
    cli()
