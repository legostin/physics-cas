"""Common report lifecycle for spectral experiments."""

import argparse
import json
import sys
import tomllib
from pathlib import Path

from . import lab
from .lean import verify
from .synthesis_lean import THEOREM


def main(argv, name, description, *, study, replay, observe, audit, summary, proofs):
    parser = argparse.ArgumentParser(prog="physics_cas " + name, description=description)
    sources = parser.add_mutually_exclusive_group(required=True)
    sources.add_argument("model", nargs="?", type=Path)
    for flag in ("replay", "resume", "audit"):
        sources.add_argument("--" + flag, type=Path)
    for flag in ("json", "emit", "read"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read):
        parser.error("Используйте --resume с --read")
    if (a.audit and (a.json or a.verify or a.emit)) or (a.replay and a.json):
        parser.error("Для генерации используйте --replay без --json")
    try:
        src = a.model or a.audit or a.resume or a.replay
        inputs = {p.resolve() for p in (src, a.read) if p}
        for path, suffix in ((a.json, ".json"), (a.emit, ".lean")):
            if path and (path.resolve() in inputs or path.suffix != suffix):
                parser.error("Проверьте выходной файл " + suffix)
        if a.audit:
            audit(json.loads(src.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(src)
            print("REPRODUCED")
        elif a.resume:
            r = observe(audit(json.loads(src.read_text())), tomllib.loads(a.read.read_text()))
        else:
            r = study(tomllib.loads(src.read_text()))
        summary(r)
        if a.verify or a.emit:
            proof = proofs.certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=proofs.LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.json:
            lab.write_file(a.json, lab.encode(r))
        return 0
    except (
        OSError,
        ValueError,
        TypeError,
        LookupError,
        ArithmeticError,
        RuntimeError,
        AttributeError,
    ) as exc:
        print(f"Ошибка {name} · {exc}", file=sys.stderr)
        return 1
