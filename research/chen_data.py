"""Extract only the quadrature points from the pinned Chen et al. Fig. 3."""

import hashlib
import re
import sys
import tarfile
import tomllib
import zlib
from decimal import Decimal as D
from pathlib import Path

FIGURE = "b9dd909fa7c2a6484c9e4b0ab7b86512ce5a4572cb88e2630716fafc7d2b05c4"
MOVE = r"1 0 0 1 ([-.0-9]+) ([-.0-9]+) cm 0 0 m"
LINE = MOVE + r"\n([-.0-9]+) ([-.0-9]+) l"


def lines(part):
    x = y = D(0)
    for a, b, dx, dy in re.findall(LINE, part):
        x, y = x + D(a), y + D(b)
        yield x, y, D(dx), D(dy)


def extract(pdf):
    if hashlib.sha256(pdf).hexdigest() != FIGURE:
        raise ValueError("Expected Fig3.pdf from arXiv:1410.7267v2")
    for match in re.finditer(rb"\bstream\r?\n", pdf):
        try:
            stream = zlib.decompress(pdf[match.end() :])
        except zlib.error:
            continue
        if stream.startswith(b"0 G\n1 J"):
            break
    else:
        raise ValueError("Missing plot stream")
    axes, markers, errors = stream.decode("latin1").split("0 0 1 RG")
    ticks = list(lines(axes.split("\nQ")[0]))
    # The page is rotated. The force axis runs toward decreasing x.
    xs = [x for x, y, dx, dy in ticks if dy == D("6.84")]
    ys = [y for x, y, dx, dy in ticks if dx == D("-6.84")]
    if xs != [D("381.78") - i * D("86.34") for i in range(4)] or ys != [
        D("153.9") + i * D("124.2") for i in range(5)
    ]:
        raise ValueError(f"Unexpected ticks {xs} {ys}")
    scale = (xs[0] - xs[-1]) / D("1.5")
    circles = re.findall("q " + MOVE + r"\n-2.22 0 .* c", markers)
    bars = list(lines(errors.split("\nQ")[0]))
    if len(circles) != 9 or len(bars) != 36:
        raise ValueError("Unexpected marker or error-bar count")
    rows = []
    for i, (cx, cy) in enumerate(circles):
        (left, y, _, _), _, (right, other, _, _), _ = bars[4 * i : 4 * i + 4]
        gap = 200 + (y - ys[0]) * 200 / (ys[1] - ys[0])
        mid = (left + right) / 2
        if not (
            y == other
            and gap == 200 + 100 * i
            and left < right
            and abs(D(cx) - mid) < D("0.1")
            and abs(D(cy) - y - D(4)) < D("0.1")
        ):
            raise ValueError(f"Marker and whiskers disagree at {gap}")
        rows.append(
            [str(int(gap)), f"{(xs[0] - mid) / scale:.3f}", f"{(right - left) / (2 * scale):.3f}"]
        )
    return rows


def main():
    with tarfile.open(sys.argv[1]) as archive:
        rows = extract(archive.extractfile("Fig3.pdf").read())
    path = Path(__file__).resolve().parents[1] / "examples/transfer/chen.toml"
    for row in rows:
        print(*row)
    if rows != tomllib.loads(path.read_text())["transfer"]["test"]["samples"]:
        raise ValueError("Digitized rows differ")
    print("REPRODUCED")


if __name__ == "__main__":
    main()
