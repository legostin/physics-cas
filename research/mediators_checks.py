"""Study 018. Replay and independent 2D checks from the physical inputs."""

import argparse
import tomllib
from fractions import Fraction as F
from pathlib import Path

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/mediators"
CASES = (
    "antimatter",
    "scalar",
    "vector",
    "without_alpha",
    "sparse",
    "recover",
    "robust",
    "robust_no_alpha",
)
LEMMAS = tuple(
    "Mediators." + s for s in ("ratio", "ray", "dual", "excluded", "interpolate", "parity")
)


def experiment(name):
    base = (
        "recover" if name == "recover" else "robust" if name.startswith("robust") else "antimatter"
    )
    data = tomllib.loads((EXAMPLES / f"{base}.toml").read_text())
    if name in ("scalar", "vector", "sparse"):
        del data["probes"]
        if name == "sparse":
            data["mediators"].update(strength=["1/10^6", "1/10^5"], sparse=True)
        else:
            data["mediators"]["sectors"] = [name]
    if name in ("without_alpha", "robust_no_alpha"):
        del data["observations"]["alpha_g"]
    return data


def require(test):
    if not test:
        raise ArithmeticError("Не прошёл контроль исследования 018")


def number(x):
    # Only literals and the two scale factors of the published files.
    return F(
        x.replace("10^10*10^5", "1000000000000000")
        .replace("10^6", "1000000")
        .replace("10^5", "100000")
    )


def reading(data, item, corner, sector, q):
    """Compute the two inequalities from accelerations, without CAS matrices."""

    def charge(body):
        anti = body in data["conjugates"]
        table = data["composition"][data["conjugates"].get(body, body)]
        val = sum(number(table[c]) * x for c, x in zip(data["channels"], q, strict=True))
        return -val if sector == "vector" and anti else val

    src = item["source"]
    source = charge(corner.get(src, src))
    k = next(k for k in ("ratio", "eta", "difference") if k in item)
    sign = -1 if sector == "vector" else 1
    x, y = [sign * charge(body) * source for body in item[k]]
    factor = number(item.get("scale", "1"))
    lo, hi = map(number, item["band"])
    if k == "ratio":
        return lo * y - factor * x, factor * x - hi * y, factor - lo, hi - factor
    den = (x + y) / 2 if k == "eta" else F(0)
    return lo * den - factor * (x - y), factor * (x - y) - hi * den, -lo, hi


def verify_result(data, record):
    obs = {**data["observations"], **data.get("probes", {})}
    corners = [{}]
    if "source_ranges" in data:
        corners = [
            {"Earth": e, "Sun": s}
            for e in data["source_ranges"]["Earth"]
            for s in data["source_ranges"]["Sun"]
        ]
    window = data["mediators"].get("strength")

    def rows(corner, sector, q):
        for name in record["readings"]:
            l, h, a, b = reading(data, obs[name], corner, sector, q)
            for x, v in ((l, a), (h, b)):
                yield x / (abs(v) or 1), v / (abs(v) or 1)

    if "modes" in record:
        models = record["modes"]
        size = sum(F(m["strength"]) for m in models)
        ray = record["status"] == "UNBOUNDED"
        if window:
            require(number(window[0]) <= size <= number(window[1]))
        else:
            require(size == (1 if ray else F(record["lower"])))
        corner = corners[record.get("vertex", 0)]
        signals = []
        for m in models:
            q = list(map(F, m["axis"]))
            w = F(m["strength"]) / sum(x * x for x in q)
            require(w > 0)
            signals.append([(x * w, b) for x, b in rows(corner, m["sector"], q)])
        for row in zip(*signals, strict=True):
            require(sum(x for x, b in row) <= (0 if ray else row[0][1]))
    if "dual" not in record:
        return
    proof = record["dual"]
    prices = proof["prices"]
    if proof["integer_weights"]:
        require(set(proof["integer_weights"]) == set(prices))
        for k, w in proof["integer_weights"].items():
            idx, side = divmod(int(k), 2)
            item = obs[record["readings"][idx]]
            factor = number(item.get("scale", "1"))
            baseline = factor if "ratio" in item else 0
            rhs = abs(number(item["band"][side]) - baseline)
            require(int(w) * rhs / factor == F(prices[k]))
    floor = F(proof["floor"])
    require(all(F(x) > 0 for x in prices.values()))
    for i, corner in enumerate(corners):
        for sector in data["mediators"].get("sectors", ["scalar", "vector"]):
            key = f"{sector}_{i}" if "source_ranges" in data else sector
            active = proof["channels"].get(key, [])
            if not active:
                continue
            values = []
            for q in ((1, 0), (0, 1), (1, 1)):
                coeff = list(rows(corner, sector, q))
                rhs = sum(F(p) * coeff[int(k)][1] for k, p in prices.items())
                if window:
                    require(all(floor * number(t) > rhs for t in window))
                else:
                    require(floor > 0 and rhs == floor * F(record["upper"]))
                values.append(
                    sum(F(p) * coeff[int(k)][0] for k, p in prices.items())
                    - floor * sum(x * x for x in q)
                )
            # Independent principal-minor test on each allowed subspace.
            a, c, both = values
            if data["channels"][0] in active:
                require(a >= 0)
            if data["channels"][1] in active:
                require(c >= 0)
            if len(active) == 2:
                require(4 * a * c >= (both - a - c) ** 2)


def controls(runs):
    counts = {}
    for name, r in runs.items():
        cases = [
            r["mediators"],
            *r.get("design", {}).get("attempts", []),
            *r.get("sparse", {}).get("attempts", []),
        ]
        for c in cases:
            require(c["status"] != "UNRESOLVED")
            verify_result(r["input"], c)
        counts[name] = len(cases)
    require(runs["antimatter"]["mediators"]["status"] == "UNBOUNDED")
    require(runs["antimatter"]["design"]["winners"] == [["deuterium_sun"]])
    for k in ("without_alpha", "robust", "robust_no_alpha"):
        plan = runs[k]["design"]
        require(
            plan["optimal"]
            and plan["complete"]
            and plan["winners"] == [["deuterium_earth", "hydrogen_sun"]]
        )
    for k in ("scalar", "vector"):
        require(F(runs[k]["mediators"]["upper"]) < F(3, 10**10))
    require(runs["recover"]["sparse"]["minimum"] == 3 and runs["sparse"]["sparse"]["minimum"] == 2)
    return {
        "independent_checks": counts,
        "minima": {k: runs[k]["sparse"]["minimum"] for k in ("sparse", "recover")},
        "target": runs["robust"]["design"]["target"],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    runs = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        runs[name] = run.report
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        source = run.certificate()
        require(exchange.replay(path).certificate() == source)
        if args.verify:
            verify(source, theorem=THEOREM)
        write_file(args.output / f"{name}.lean", source)
        print(name, run.report["mediators"]["status"], flush=True)
    write_file(args.output / "controls.json", encode(controls(runs)))
    if args.verify:
        verify((EXAMPLES / "Bound.lean").read_text(), theorem="Mediators.blind", also=LEMMAS)
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
