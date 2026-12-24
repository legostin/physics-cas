"""Generate dual certificates, primal checks and invisible-direction identities."""

from fractions import Fraction as Q

from . import revise
from .campaign_lean import Certificates
from .synthesis_lean import _real

LEMMAS = tuple(
    "Revise." + x for x in ("parallel", "cycle", "invisible", "tight", "coupling", "charged_energy")
)


def certificate(report):
    proof = Certificates()
    r = revise.audit(report, proof=proof)
    dictionary = {v["term"]: v for v in r["library"]}
    for model in r.get("results", {}).values():
        sparse = model.get("sparse", {})
        if weights := sparse.get("invisible"):
            for i in range(len(r["rows"]) + 1):

                def at(name, i=i):
                    t = dictionary[name]
                    return t["column"][i] if i < len(r["rows"]) else t["future"]

                terms = [f"{_real(Q(v))} * {_real(Q(at(k)))}" for k, v in weights.items()]
                proof.number(" + ".join(terms) + f" = {int(i == len(r['rows']))}")
        if "minimum" in model.get("frontier", {}) and sparse:
            a = Q(model["layers"][model["chosen"]]["minimum"])
            b = Q(model["frontier"]["minimum"])
            proof.number(f"{_real(a)} {'<' if a < b else '≤'} {_real(b)}")
        if "reading" in r["input"] and "uniform" in sparse and not model["uniform_retained"]:
            from .latent_models import band

            v, e = band(r["input"]["reading"])
            for a, b in sparse["uniform"]:
                if a is not None and Q(a) > v + e:
                    proof.number(f"{_real(v + e)} < {_real(Q(a))}")
                else:
                    proof.number(f"{_real(Q(b))} < {_real(v - e)}")
    return (
        "-- Numeric LP certificates for response revisions and transfer.\n"
        "-- Graph and matrix construction, branch coverage and support search are external.\n"
        "import PhysicsCAS.Revise\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
