"""Generate independent flux data by multiplying physical boundary transfer matrices."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.drive_models import check
from physics_cas.drive_search import serialize

ROOT = Path(__file__).resolve().parents[1] / "examples"
TRUE = tuple(map(Q, (1, 3, 6, 2, "34/13")))
OTHER = tuple(map(Q, (1, "3/5", "57/55", "646/143", "34/13")))
PAIRED = tuple(map(Q, (1, 2, "2/3", 1)))


def physical(media, x, s):
    # Compute in the basis (1,u) with |u|=1, u²=2xu−1.
    # Across a span multiply the right-to-left transfer matrix by 2 sqrt(su).
    def add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def scale(a, c):
        return (a[0] * c, a[1] * c)

    def plus(a, c):
        return (a[0] - c * a[1], a[1] + c * (a[0] + 2 * x * a[1]))

    def norm(a):
        return a[0] ** 2 + 2 * x * a[0] * a[1] + a[1] ** 2

    field, flux = (Q(1), Q(0)), (media[-1], Q(0))
    for z in reversed(media[1:-1]):
        field, flux = (
            add(plus(field, s), scale(plus(flux, -s), 1 / z)),
            add(scale(plus(field, -s), z), plus(flux, s)),
        )
    U = scale(field, media[0])
    a, b = add(U, flux), add(U, scale(flux, -1))
    R = norm(b) / norm(a)
    T = 4 * media[0] * media[-1] * (4 * s) ** (len(media) - 2) / norm(a)
    real = (a[0] * b[0] + x * (a[0] * b[1] + a[1] * b[0]) + a[1] * b[1]) / norm(a)
    check(0 <= R < 1 and 0 < T <= 1 - R)
    return R, T, real


def raw(media, angles, s=Q(1)):
    out = []
    for i, x in enumerate(angles):
        f = Q(i + 3, i + 2)
        r, t, _ = physical(media, x, s)
        row = [x, f, r * f] if s == 1 else [x, f, r * f, t * f]
        out.append(list(map(str, row)))
    return out


def plan(error="1/200", radius=True):
    points = {}
    for j in range(9):
        x = str(Q(j, 4) - 1)
        points[f"free{j}"] = ["left", x, "1", "1", error, 1]
        if radius:
            points[f"pad{j}"] = ["left", x, "49/100", "51/100", error, 1]
            points[f"pass{j}"] = ["through", x, "49/100", "51/100", error, 1]
    return {
        "order": 3,
        "left": "1",
        "right": "34/13",
        "samples": raw(TRUE, [Q(-1), Q(-1, 2), Q(1, 2)]),
        "points": points,
        "budget": 1,
    }


def readout(media, attenuation, offset):
    r, _, _ = physical(media, Q(0), attenuation)
    return {"opened": {"pad4": str(r + offset)}}


def radial(media):
    n = len(media) - 2
    angles = [Q(2 * i, n) - 1 for i in range(n)]
    return {
        "order": n,
        "left": str(media[0]),
        "right": str(media[-1]),
        "samples": raw(media, angles),
        "sweep": {"radius": "1/2", "samples": raw(media, angles, Q(1, 2))},
    }


def long_profile():
    return tuple(Q(i + 1) if i % 2 == 0 else Q(1, i + 1) for i in range(18))


def cases():
    menu = plan()
    opened = readout(TRUE, Q(101, 200), Q(1, 500))
    other = readout(OTHER, Q(99, 200), Q(-1, 400))
    pair = radial(PAIRED)
    pair["points"] = {
        "reflected": ["left", "0", "1/2", "1/2", "1/100", 1],
        "transmitted": ["through", "-1", "1/2", "1/2", "1/100", 1],
        "phase": ["real", "-1", "1", "1", "1/100", 2],
    }
    pair["budget"] = 2
    short = radial(TRUE)
    bad = radial(TRUE)
    bad["sweep"]["radius"] = "3/5"
    severe = radial(long_profile())
    contrast = radial(tuple(map(Q, ["1", "1/2"] * 4 + ["1/10", "1/20"] + ["1/4", "1/8"] * 4)))
    contrast["stress"] = "1/200"
    contrast["budget"] = 1
    contrast["points"] = {
        f"test{i}_{j}": ["left", str(x), value, value, "1/200", 1]
        for i, value in enumerate(("1/2", "3/4", "9/10", "1"))
        for j, x in enumerate((Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1)))
    }
    studies = {
        "contrast": contrast,
        "plan": menu,
        "opened": menu | opened,
        "other": menu | other,
        "lossless": plan(radius=False),
        "noisy": plan("3/100"),
        "two": short,
        "pair": pair,
        "wrong": bad,
        "long": severe,
    }
    parts = {"read": opened, "second": other}
    for channel in ("direct", "dual"):
        parts[channel] = {"profile": "m01", "region": 1, "speed": "2", "channel": channel}
    return studies, parts


def rebuild(write=False):
    studies, parts = cases()
    for key, spec in (studies | parts).items():
        f = ROOT / "scatter" / (key + ".toml")
        txt = serialize(spec)
        if write:
            f.write_text(txt)
        check(f.read_text() == txt)
    return studies, parts


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    rebuild(p.parse_args().write)
