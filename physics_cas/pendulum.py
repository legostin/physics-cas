"""Check a proposed fast oscillation, the matching spectrum and additional readouts."""

import json
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q

from . import evolve, exposure, lab
from .casimir_shells import check
from .levels_models import number
from .pendulum_model import calibrate, orbit, prepare
from .pendulum_wave import Wave
from .radiative import interval

FORMAT = "physics-cas/pendulum/1"


def probe(w, rows, T, tol, error):
    """A common unknown level in the inherited one-sided table, relative days."""
    wave = replace(w, offset=Q(0))
    bounds = []
    for i, r in enumerate(rows):
        check(abs(r.t) + r.width <= T, "Окно за пределами траектории")
        t = r.t + wave.reference
        z = evolve.trace(wave, t - r.width, t + r.width, tol, error)
        bounds.append((i, r.side, r.y - z.lo, r.y - z.hi, r.y - z.a, r.y - z.b))
    # Require every instant to pass. At sample points the inner witnesses
    # can disprove that robust requirement even though some times may work.
    l, i = max((x, j) for j, s, x, _, _, _ in bounds if s == 1)
    h, k = min((y, j) for j, s, _, y, _, _ in bounds if s == -1)
    x = max(v for _, s, _, _, v, _ in bounds if s == 1)
    y = min(v for _, s, _, _, _, v in bounds if s == -1)
    return {
        "count": len(rows),
        "offset": [str(l), str(h)],
        "active": [i, k],
        "outer": [str(x), str(y)],
        "status": "possible" if l <= h else "miss" if x > y else "open",
    }


def transfer(w, channels, T, tol, error):
    check(isinstance(channels, dict) and 1 <= len(channels) <= 32)
    result = {}
    for key, row in channels.items():
        check(isinstance(key, str) and key and isinstance(row, dict) and "response" in row)
        r = row["response"]
        if isinstance(r, list):
            c = interval(r)
            check(c.lo * c.hi > 0 and row.get("level") == "free")
            values = sorted({c.lo, c.hi})
        else:
            values = [number(r)]
        tests = [evolve.channel(w, row | {"response": str(v)}, T, tol, error) for v in values]
        result[key] = {
            "coefficients": list(map(str, values)),
            "endpoints": tests,
            "status": "possible" if all(t["status"] == "possible" for t in tests) else "open",
        }
    return result


def study(spec):
    t = prepare(spec)
    out = {"format": FORMAT, "input": deepcopy(spec), "dimension": t.model["dimension"]}
    z = calibrate(t, spec["source"])
    out["calibration"] = z
    if z["status"] == "open":
        check("channels" not in spec, "Нужна доказанная граница траектории")
        return out | {"status": "open", "by": z["by"]}
    o = orbit(t, z)
    out["orbit"] = o
    if o["status"] == "open":
        check("channels" not in spec, "Нужна доказанная граница траектории")
        return out | {"status": "open", "by": o["by"]}
    w = Wave.load(o["reference"])
    tol = Q(1, 1000)
    e = Q(o["total_error"])
    out["probe"] = probe(w, t.clock.rows, t.horizon, tol, e)
    if "channels" in spec:
        out["channels"] = transfer(w, spec["channels"], t.horizon, tol, e)
    return out | {"status": "bounded"}


def generate(parent, extra):
    check(
        parent.get("format") == exposure.FORMAT
        and isinstance(extra, dict)
        and "source" not in extra
    )
    return study(extra | {"source": parent["input"]})


def observe(parent, extra):
    check(
        parent.get("format") == FORMAT
        and isinstance(extra, dict)
        and extra
        and "source" not in extra
    )
    return study(parent["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Не воспроизводятся параметры траектории")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    print("Траектория", z["status"], z.get("by", ""))
    if z["status"] == "bounded":
        print("Интервал λ", *(f"{float(Q(v)):.8g}" for v in z["calibration"]["matched"]["scale"]))
        print("Верхняя оценка ошибки сигнала", z["orbit"]["total_error"])
        print("Сокращённый ряд", z["probe"]["status"])
        for k, v in z.get("channels", {}).items():
            print(k, v["status"])


def main(argv):
    from . import pendulum_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "pendulum",
        "Проверка нелинейной траектории с жёсткой периодической модой",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=pendulum_lean,
    )
