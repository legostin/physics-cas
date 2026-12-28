"""Study 083. Search at fixed cost and on the minimum-size frontier of 082."""

import tomllib

from .inputs_toml import write
from .shield_inputs import LOCAL, ROOT

EX = ROOT / "examples/vacuum"
OUT = ROOT / "reports/vacuum"
FLOW = ROOT / "examples/workflow/vacuum.toml"
NAMES = {"full": "mixPPP", "other": "mixPPN", "weak": "mixPNP", "last": "mixPNN"}
SCAN = {"scan": "full", "flip": "other", "soft": "weak", "final": "last"}


def inputs():
    parents = {f"src{k}": {"degree": 3, "profile": v, "probe": {}} for k, v in NAMES.items()}
    parents["srcskew"] = parents["srcfull"] | {"scheme": [8, 1, 3]}
    parents["srcreverse"] = parents["srcfull"] | {"scheme": [8, 1, 5]}
    base = {"field": "qcd", "limit": "1/100"}
    source = {"degree": 3, "scheme": [10, 1, 4], "hessians": LOCAL}
    plain = {
        "toy": {"source": source, "coupling": [-7, -5], "limit": "1/200"},
        "wrong": {"source": source, "coupling": [5, 7], "limit": "1/200"},
    }
    cases = {k: base | {"frontier": 10} for k in NAMES}
    cases.update({k: {"field": "qcd", "budget": 10, "limit": "1/200"} for k in SCAN})
    cases.update({k: base for k in ("aligned", "skew", "reverse")})
    updates = {"wide": {"limit": "1/100"}, "small": {"limit": "1/5000"}}
    return parents, plain, cases, updates


def load(k):
    return tomllib.loads((EX / f"{k}.toml").read_text())


def recipe():
    parents, plain, cases, updates = inputs()
    steps = []

    def add(key, op, src, path, status, via="", check=""):
        head = f'[[steps]]\nname = "{key}"\n{op} = "{src}"\n'
        if via:
            head += f'via = "{via}"\n'
        steps.append(
            head + f'file = "../{path}.toml"\n[steps.expect]\nstatus = "{status}"\n' + check
        )

    add("seed", "run", "predict", "predict/order_base", "unresolved")
    for k in parents:
        add(k, "export", "seed", "vacuum/" + k, "cancelled", "shield")
    for k in plain:
        add(k, "run", "vacuum", "vacuum/" + k, "unresolved" if k == "toy" else "refuted")
    for k in cases:
        src = SCAN.get(k, "full" if k == "aligned" else k)
        extra = ""
        if k in SCAN:
            extra = '"counts.passes" = 2\n"counts.saddle" = 4\n"counts.clock" = 3\n'
        if k in NAMES:
            extra = '"counts.saddle" = 27\n"counts.clock" = 8\n'
        add(
            k,
            "export",
            "src" + src,
            "vacuum/" + k,
            "unresolved" if k in SCAN else "refuted",
            "vacuum",
            extra,
        )
    for k in updates:
        add(k, "observe", "scan", "vacuum/" + k, "unresolved", check='"counts.passes" = 2\n')
    return "\n".join(steps)


if __name__ == "__main__":
    a, b, c, d = inputs()
    write(EX, a | b | c | d)
    FLOW.write_text(recipe())
