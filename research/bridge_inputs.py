"""Independent check of study 031 example construction.

Published decimal central values and half-widths are transcribed here.
Full references, transition conventions and limitations in 031-bridge.md.
"""

import re
from fractions import Fraction as Q

from physics_cas.bridge_models import check, read
from research.bridge_checks import spec

# CODATA 2022, H/D transition inputs A6, A5, A10, A13, A22 in kHz.
H = ("2466061413187.035", "0.010")
SHIFT = ("670994334.606", "0.015")
P = "1836.152673426"
D = "3670.482967655"
MU = "206.7682827"
DATA = {
    "H12": (P, 1, *H),
    "D12": (D, 1, Q(H[0]) + Q(SHIFT[0]), Q(H[1]) + Q(SHIFT[1])),
    "H28": (P, 1, "770649350012.0", "8.6"),
    "D28": (D, 1, "770859041245.7", "6.9"),
    "H13": (P, 1, "2922743278671.5", "2.6"),
    # Meyer et al., Fee et al., and arXiv:2512.16018 in MHz.
    "Mu12": (MU, 1000, "2455528941.0", "9.8"),
    "Ps12a": ("1", 1000, "1233607216.4", "3.2"),
    "Ps12b": ("1", 1000, "1233607224.1", "6.0"),
}


def spectra():
    s = spec("lines")
    other = spec("exchange")
    check(other["domain"][0].pop("exchange") == [["m", "M"]] and other == s)
    d = read(s).domains[0]
    check(set(DATA) == {r.name for r in d.train + d.test})
    for row in d.train + d.test:
        mass, mult, center, error = DATA[row.name]
        low, high = mult * (Q(center) - Q(error)), mult * (Q(center) + Q(error))
        check(row.axis == tuple(map(Q, re.findall(r"[0-9]", row.name))))
        check(row.values == (1, Q(mass)) and row.y == (low, high))


def inward(kind, u, r):
    if kind == "gravity":
        G, M, m = u
        force = G * M * m / r**2
    else:
        K, Q0, q, M, m = u
        force = -K * Q0 * q / r**2
    return force / m, force / M


def synthetic(name):
    p = read(spec(name))
    for d in p.domains:
        for row in d.train + d.test:
            a, b = inward(d.name, row.values, row.axis[0])
            if name == "binary":
                check(row.y == (a + b, a + b))
            else:
                check(row.y[0] == row.y[1] and row.y[0] ** 2 == a * row.axis[0])
        if d.name == "electric":
            for row in d.probes:
                if row.name == "both":
                    check(inward("electric", row.values, row.axis[0])[0] * row.axis[0] == 9)
    for row in p.combined:
        check(row.values[0][-2:] == row.values[1][-2:])
        terms = [inward(d.name, u, row.axis[0]) for d, u in zip(p.domains, row.values, strict=True)]
        value = sum(a for a, _ in terms) + sum(b for _, b in terms)
        check(row.y == (value, value))


if __name__ == "__main__":
    spectra()
    for name in ("binary", "orbit", "ambiguity"):
        synthetic(name)
    print("INPUTS_CHECKED")
