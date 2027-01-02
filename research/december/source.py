"""Materialize the selected import closures from a pinned Git tree.

Do not modify Physics CAS's Lean dependencies. A missing module fails the
target build. Every selected source byte must match the original Git blob.
"""

import hashlib
import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
REVISION = "a2bbc6fd79ca59f967fa6599169d1e688ca75185"
COMPARATOR = "d03acab154d269c06e60e4de7e4cc85deebff94b"
EXPORTER = "076e8e57707e813375e8f9da8bf989799ace9680"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
MATH = "https://github.com/openai/math.git"
FRO = "https://github.com/leanprover/comparator.git"

PROJECT = f"""name = "OAI"
version = "0.1.0"
defaultTargets = ["OAI"]
[leanOptions]
autoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"
[[lean_lib]]
name = "OAI"
globs = ["OAI.+"]
[[lean_lib]]
name = "ComparatorChallenges"
globs = ["ComparatorChallenges.+"]
"""


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@dataclass(frozen=True)
class Case:
    title: str
    folder: str
    root: str
    sub: str
    theorem: str
    count: int
    digest: str

    def work(self, root):
        """Keep distinct closed module inventories even when their package names overlap."""
        return root / "cosmos" if self.folder == "cosmic" else root

    @property
    def config(self):
        return {
            "challenge_module": "ComparatorChallenges." + self.title,
            "solution_module": "OAI.MathematicalPhysics."
            + self.root
            + "."
            + self.sub
            + "."
            + self.title,
            "theorem_names": ["OAI.MathematicalPhysics." + self.theorem],
            "definition_names": [],
            "permitted_axioms": AXIOMS,
            "enable_nanoda": True,
        }

    @property
    def library(self):
        return "OAI/MathematicalPhysics/" + self.root

    @property
    def task(self):
        return "ComparatorChallenges/" + self.title

    def sources(self):
        data = (HERE / (self.title + ".txt")).read_bytes()
        require(hashlib.sha256(data).hexdigest() == self.digest, "Changed list of source modules")
        rows = data.decode().splitlines()
        require(len(rows) == self.count and rows == sorted(set(rows)), "Invalid source inventory")
        require(all(re.fullmatch(r"\w+(\.\w+)*", s) for s in rows), "Unexpected module name")
        names = [self.library + "/" + s.replace(".", "/") + ".lean" for s in rows]
        require(self.config["solution_module"].replace(".", "/") + ".lean" in names, "Root missing")
        return names


CASES = {
    "cosmic": Case(
        "CosmicCensorship",
        "cosmic",
        "VacuumCollapse",
        "CosmicCensorship",
        "VacuumCollapse.CosmicCensorship.cosmicCensorship",
        4295,
        "0e9aceab6ec91f6b7e7af36a6a47619218cb2e68efeb74d64dfe5210d37a6198",
    ),
    "focus": Case(
        "VacuumWaveFocusing",
        "focus",
        "VacuumCollapse",
        "LightFocusing",
        "VacuumCollapse.LightFocusing.Beam.Observation.vacuumWaveFocusing",
        651,
        "ba78c45746e6fa6ef89e632b406af3945400c84d767acf1b739b815b701bd22c",
    ),
    "ent": Case(
        "NewtonianEntanglement",
        "ent",
        "NewtonianGravity",
        "Five",
        "NewtonianEntanglement.sixBodyEntanglement",
        1423,
        "e7c4a83e072660ff79332b15ee1092ee825154937c81329136d768158b5c0a7a",
    ),
}


def git(base, *args, data=None):
    return subprocess.check_output(
        [
            "git",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "credential.helper=",
            "-c",
            "fetch.negotiationAlgorithm=noop",
            *args,
        ],
        cwd=base,
        input=data,
        env=os.environ | {"GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0"},
    )


def checkout(path, url, rev, *, partial=False):
    require(
        url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", rev),
        "Unpinned Git dependency",
    )
    if not (path / ".git").exists():
        path.mkdir(parents=True, exist_ok=True)
        require(not any(path.iterdir()), f"Expected empty repository directory at {path}")
        git(path, "init", "-q")
        git(path, "remote", "add", "origin", url)
        if partial:
            git(path, "config", "remote.origin.promisor", "true")
            git(path, "config", "remote.origin.partialclonefilter", "blob:none")
    require(
        git(path, "remote", "get-url", "origin").decode().strip().removesuffix(".git")
        == url.removesuffix(".git"),
        f"Unexpected remote in {path}",
    )
    if (
        git(
            path,
            "--no-lazy-fetch",
            "cat-file",
            "--batch-check=%(objecttype)",
            data=(rev + "\n").encode(),
        ).strip()
        != b"commit"
    ):
        extra = ["--filter=blob:none"] if partial else []
        git(path, "fetch", "--no-tags", "--depth=1", *extra, "origin", rev)
    if not partial:
        if git(path, "branch", "--show-current").strip() and not git(path, "ls-files").strip():
            git(path, "checkout", "-q", "--detach", rev)
        check_revision(path, rev)


def check_revision(path, rev):
    require(git(path, "rev-parse", "HEAD").decode().strip() == rev, f"Revision mismatch in {path}")
    require(
        not git(path, "status", "--porcelain", "--untracked-files=no"),
        f"Changed tracked files in {path}",
    )


def put(p, raw, create):
    if not p.exists() and create:
        p.parent.mkdir(exist_ok=True, parents=True)
        p.write_bytes(raw)
    require(p.is_file() and p.read_bytes() == raw, f"Source or metadata mismatch in {p}")


def objects(repo, files, create):
    listing = git(repo, "ls-tree", "-r", "-z", REVISION, "lean/")
    tree = {}
    for line in listing.split(b"\0"):
        if line:
            info, name = line.split(b"\t", 1)
            name = name.decode().removeprefix("lean/")
            if name in files:
                require(info.startswith(b"100644 blob "), f"Expected regular file {name}")
                tree[name] = info.split()[-1]
    require(set(tree) == set(files), "Missing files in math repository")
    ordered = sorted(tree)
    request = b"".join(tree[f] + b"\n" for f in ordered)
    present = git(repo, "--no-lazy-fetch", "cat-file", "--batch-check", data=request).splitlines()
    need = [line.split()[0] for line in present if line.endswith(b" missing")]
    if need:
        require(create, "Sources missing locally, run the prepare stage")
        git(
            repo,
            "fetch",
            "--no-tags",
            "--no-write-fetch-head",
            "--no-auto-gc",
            "--no-recurse-submodules",
            "origin",
            "--stdin",
            data=b"\n".join(need) + b"\n",
        )
    raw = git(repo, "--no-lazy-fetch", "cat-file", "--batch", data=request)
    offset = 0
    for name in ordered:
        end = raw.index(b"\n", offset)
        oid, kind, size = raw[offset:end].split()
        body = raw[end + 1 : end + 1 + int(size)]
        offset = end + 2 + int(size)
        blob_id = hashlib.sha1(b"blob " + size + b"\0" + body).hexdigest().encode()
        require(blob_id == oid == tree[name] and kind == b"blob", f"Git blob mismatch for {name}")
        yield name, body
    require(offset == len(raw), "Unexpected trailing data")


def sources(base, case, create=False):
    repo = base / "source"
    if create:
        checkout(repo, MATH, REVISION, partial=True)
    project = base / "light"
    task = base / case.folder
    names = set(case.sources())
    extra = {"lean-toolchain", "lake-manifest.json", case.task + ".lean", case.task + ".json"}
    data = {}
    size = lines = 0
    inventory = hashlib.sha256()
    for name, raw in objects(repo, names | extra, create):
        if name in names:
            put(project / name, raw, create)
            size += len(raw)
            lines += raw.count(b"\n")
            inventory.update(name.encode() + b"\0" + hashlib.sha256(raw).digest())
        else:
            data[name] = raw
    text = data[case.task + ".lean"]
    config = data[case.task + ".json"]
    require(json.loads(config) == case.config, "Unexpected challenge definition")
    put(project / (case.task + ".lean"), text, create)
    put(task / "config.json", config, create)
    require(data["lean-toolchain"].decode().strip() == TOOLCHAIN, "Toolchain mismatch")
    put(project / "lean-toolchain", data["lean-toolchain"], create)
    require(
        {str(z.relative_to(project)) for z in (project / case.library).rglob("*.lean")} == names,
        "Unlisted source files",
    )
    return {
        "source_revision": REVISION,
        "case": case.title,
        "module_count": len(names),
        "bytes": size,
        "line_feeds": lines,
        "sources_sha256": inventory.hexdigest(),
        "challenge_sha256": hashlib.sha256(text).hexdigest(),
        "config_sha256": hashlib.sha256(config).hexdigest(),
    }, json.loads(data["lake-manifest.json"])


def check_or_checkout(path, url, rev, create):
    if create:
        checkout(path, url, rev)
    else:
        check_revision(path, rev)


def prepare(base, case, create=False):
    result, manifest = sources(base, case, create)
    comp = base / "comparator"
    proj = base / "light"
    pkgs = proj / ".lake/packages"
    check_or_checkout(comp, FRO, COMPARATOR, create)
    exp = json.loads((comp / "lake-manifest.json").read_text())["packages"][0]
    require(exp["name"] == "lean4export" and exp["rev"] == EXPORTER, "Exporter pin mismatch")
    check_or_checkout(comp / ".lake/packages/lean4export", exp["url"], EXPORTER, create)
    versions = {i["name"]: i for i in manifest["packages"]}
    math = versions["mathlib"]
    require(math["rev"] == MATHLIB, "Mathlib pin mismatch")
    check_or_checkout(pkgs / "mathlib", math["url"], MATHLIB, create)
    more = json.loads((pkgs / "mathlib/lake-manifest.json").read_text())["packages"]
    for p in more:
        name = p["name"]
        require(
            re.fullmatch("[A-Za-z0-9_-]+", name) and p["rev"] == versions[name]["rev"],
            "Package mismatch",
        )
        check_or_checkout(pkgs / name, p["url"], p["rev"], create)
    manifest["name"] = "OAI"
    manifest["packages"] = [math, *(versions[p["name"]] for p in more)]
    for spec in manifest["packages"]:
        spec["inherited"] = spec["name"] != "mathlib"
    put(proj / "lake-manifest.json", json.dumps(manifest, indent=2).encode(), create)
    put(proj / "lakefile.toml", PROJECT.encode(), create)
    result["dependency_revisions"] = {d["name"]: d["rev"] for d in manifest["packages"]}
    result.update(comparator=COMPARATOR, lean4export=EXPORTER)
    return result
