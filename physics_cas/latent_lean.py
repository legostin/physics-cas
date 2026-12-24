"""Compile dual inequalities and concrete normal equations into Lean."""

from fractions import Fraction as Q

from . import latent
from .latent_lp import constraints, negate, prepare
from .latent_models import check, read
from .relation_lean import RelationProof
from .repair_fit import unpack
from .synthesis_lean import _real

LEMMAS = tuple("Latent." + name for name in ("projection", "blind", "interval", "interpolate"))


def duals(proof, p, g):
    mode = g["mode"]
    setup = prepare(p, tuple(g["effects"]), mode)
    objective = setup[3]
    for node in g["leaves"]:
        rows = constraints(p, mode, setup, node["signs"], node["split"])

        def record(data, target, bound, rows=rows):
            weights = unpack(data, len(rows))
            used = tuple(rows[j] for j in weights)
            cert = used, target, bound, tuple(weights.values())
            if cert not in proof.checked:
                proof.checked.add(cert)
                proof.bound(*cert)

        if "conflict" in node:
            w = unpack(node["conflict"], len(rows))
            bound = sum(rows[i][1] * v for i, v in w.items())
            check(bound < 0)
            record(node["conflict"], (Q(0),) * len(objective), bound)
            proof.claim(f"{_real(bound)} < 0", "norm_num")
        elif "bound" in node:
            item = node["bound"]
            record(item["dual"], negate(objective), Q(item["value"]))
        elif "bounds" in node:
            for target, item in zip((negate(objective), objective), node["bounds"], strict=True):
                if "dual" in item:
                    record(item["dual"], target, Q(item["value"]))


def equations(proof, p, example):
    u = tuple(map(Q, example["normal"]))
    for row in p.rows:
        record = example["rows"][row.name]
        y = row.project(tuple(map(Q, record["readings"])))
        expr = " + ".join(f"{_real(a)}*{_real(b)}" for a, b in zip(y, u, strict=True))
        proof.claim(f"{expr} = {_real(Q(record['response']))}", "norm_num")


def certificate(report):
    r = latent.audit(report)
    p = read(r["input"])
    proof = RelationProof()
    if "silent" in r:
        duals(proof, p, r["silent"])
    for item in r["trials"]:
        for key in ("silent", "proof"):
            if key in item:
                duals(proof, p, item[key])
        if "model" in item:
            equations(proof, p, item["model"])
    return (
        "-- Certificates for the compiled inequalities and normal equations. Branch coverage,\n"
        "-- physical interpretation, data and coordinate conversion are external.\n"
        "import PhysicsCAS.Latent\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
