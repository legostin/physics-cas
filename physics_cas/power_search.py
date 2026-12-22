"""Fit one physical realization and one calibration per detector across a whole run."""

from fractions import Fraction as Q

from . import lab
from .drive_fit import old
from .drive_models import check
from .enclose_family import Band
from .power_contrast import discover
from .power_models import read
from .power_structure import compare
from .rational_box import Ratio, bisect, enclose
from .response_extend import check_branch
from .response_models import q, z
from .response_search import pair_names, plans


def sample(p):
    signals, poles, forecasts = {}, {}, {}
    for name, m in p.models.items():
        forecasts[name] = {}
        for key, (label, a, b, e, _) in p.points.items():
            device = p.detectors[label]
            sub = {q: a, z: b}
            f = Ratio.compile(m.channels[device.mode].subs(sub), m.det.subs(sub), m.params)
            r = enclose(f, m.bounds, m.bounds, min(6, p.depth)) if m.regular(a) else None
            if r is None:
                poles.setdefault(key, []).append(name)
                continue
            signals[name, key] = f
            span = device.gain * r + device.offset + Band(-e, e)
            forecasts[name][key] = {"q": str(a), "signal": r.show(), "reading": span.show()}
    return signals, poles, forecasts


class Fit:
    def __init__(self, p, signals, names, data, keys):
        self.p = p
        self.signals = signals
        self.names = names
        self.data = data
        self.keys = keys
        self.all = tuple(sorted(data)) + tuple(keys)
        self.bounds = tuple(r for name in names for r in p.models[name].bounds)
        self.groups = sorted({p.points[k][0] for k in self.all})
        self.index = {
            (name, label): 2 * (i * len(self.groups) + j)
            for i, name in enumerate(names)
            for j, label in enumerate(self.groups)
        }
        self.cal = tuple(
            r
            for _, label in self.index
            for r in (p.detectors[label].gain, p.detectors[label].offset)
        )

    def evaluate(self, box, center):
        signals = {}
        pos = 0
        for name in self.names:
            n = len(self.p.models[name].params)
            sub = box[pos : pos + n]
            pos += n
            for k in self.all:
                f = self.signals[name, k]
                if center:
                    x = f.value(sub)
                    check(x is not None)
                    signals[name, k] = Band(x, x)
                else:
                    signals[name, k] = f.bounds(sub)
        return signals

    def faces(self, signals):
        rows = []
        n = len(self.cal)

        def add(terms, b):
            row = [Q(0)] * n
            for i, x in terms:
                row[i] += x
            rows.append((tuple(row), b))

        for i, r in enumerate(self.cal):
            add([(i, 1)], r.hi)
            add([(i, -1)], -r.lo)
        for k in self.all:
            label, _, _, e, _ = self.p.points[k]
            for sign in (1, -1):

                def terms(name, s, label=label, k=k):
                    i = self.index[name, label]
                    r = signals[name, k]
                    return [(i, r.lo if s > 0 else -r.hi), (i + 1, s)]

                # Unknown pole-free bounds are dropped only in the outer relaxation.
                if k in self.data:
                    for name in self.names:
                        if signals[name, k] is not None:
                            add(terms(name, sign), e + sign * self.data[k])
                elif all(signals[name, k] is not None for name in self.names):
                    a, b = self.names
                    add(terms(a, sign) + terms(b, -sign), 2 * e)
        return rows

    def witness(self, point, signals, sol):
        cal = list(map(Q, sol["point"]))
        readings = {}
        for k in self.keys:
            label, _, _, e, _ = self.p.points[k]
            shared = None
            for name in self.names:
                i = self.index[name, label]
                y = signals[name, k].lo * cal[i] + cal[i + 1]
                window = Band(y - e, y + e)
                shared = window if shared is None else shared.meet(window)
                check(shared is not None)
            readings[k] = str(shared.mid)
        return {
            "status": "overlap" if len(self.names) == 2 else "witness",
            "parameters": list(map(str, point)),
            "calibration": sol,
            "detectors": self.groups,
            "common": readings,
        }

    def run(self, saved=None):
        if saved is not None and "parameters" in saved:
            x = tuple(map(Q, saved["parameters"]))
            check(
                len(x) == len(self.bounds)
                and all(r.contains(v) for r, v in zip(self.bounds, x, strict=True))
            )
            s = self.evaluate(x, True)
            sol = check_branch(self.faces(s), saved["calibration"]) if self.all else {"point": []}
            return self.witness(x, s, sol)
        if saved is not None and saved["status"] == "unresolved":
            # There is no certificate to audit at the search limit.
            return self.run()

        def center(box):
            point = tuple(r.mid for r in box)
            s = self.evaluate(point, True)
            sol = check_branch(self.faces(s), None) if self.all else {"point": []}
            if "point" in sol:
                return self.witness(point, s, sol)

        def walk(box, depth, prior):
            if prior is None and depth == self.p.depth and (exact := center(box)):
                return exact
            if prior is None or "dual" in prior:
                rows = self.faces(self.evaluate(box, False))
                sol = check_branch(rows, prior)
                if "dual" in sol:
                    return sol
                check(prior is None)
            if prior is None and depth != self.p.depth and (exact := center(box)):
                return exact
            cut = bisect(box, self.bounds)
            if depth == 0 or not cut:
                return {"status": "unresolved"}
            children = []
            for j, half in enumerate(cut[1]):
                r = walk(half, depth - 1, old(prior, "children", j))
                if "parameters" in r:
                    return r
                children.append(r)
            if any("status" in r for r in children):
                return {"status": "unresolved"}
            return {"cut": cut[0], "children": children}

        tree = walk(self.bounds, self.p.depth, old(saved, "cover"))
        if "status" in tree:
            return tree
        return {"status": "separated" if len(self.names) == 2 else "excluded", "cover": tree}

    def conflicts(self, tree, box=None):
        box = self.bounds if box is None else box
        if "dual" in tree:
            yield self.faces(self.evaluate(box, False)), tree["dual"]
        else:
            i, children = bisect(box, self.bounds)
            check(i == tree["cut"])
            for h, c in zip(children, tree["children"], strict=True):
                yield from self.conflicts(c, h)


def study(spec, saved=None):
    p = read(spec)
    signals, poles, forecasts = sample(p)
    check(not set(p.data) & set(poles), "Не исключена сингулярность на исходных данных")
    training = {
        k: Fit(p, signals, [k], p.data, ()).run(old(saved, "training", k)) for k in p.models
    }
    active = [k for k in p.models if training[k]["status"] != "excluded"]
    options = [k for k in p.points if k not in p.data and not set(active) & set(poles.get(k, ()))]
    trials, scores = [], []
    for cost, keys in plans(p, options):
        pairs = {}
        for a, b, name in pair_names(active):
            pairs[name] = Fit(p, signals, [a, b], p.data, keys).run(
                old(saved, "plan", "trials", len(trials), "pairs", name)
            )
        removed = [k for k, v in pairs.items() if v["status"] == "separated"]
        scores.append((-len(removed), cost, len(keys), keys))
        trials.append({"points": list(keys), "cost": cost, "pairs": pairs, "separated": removed})
    i = min(range(len(scores)), key=scores.__getitem__)
    plan = {
        "active": active,
        "choice": i,
        "trials": trials,
        "selected": trials[i]["points"],
        "separated": trials[i]["separated"],
    }
    result = {
        "format": "physics-cas/power/1",
        "input": spec,
        "models": {k: v.info for k, v in p.models.items()},
        "poles": poles,
        "forecasts": forecasts,
        "training": training,
        "structure": compare(p),
        "contrasts": discover(p, plan),
        "plan": plan,
    }
    if "opened" in spec:
        check(
            p.opened and sorted(p.opened) == plan["selected"],
            "Нужны в точности выбранные измерения",
        )
        result["validation"] = {
            name: Fit(p, signals, [name], p.data | p.opened, ()).run(old(saved, "validation", name))
            for name in active
        }
    return result


def audit(r):
    fresh = study(r["input"], r)
    check(lab.encode(fresh) == lab.encode(r), "Не подтверждены свидетельства power")
    return fresh


def observe(r, values):
    check(isinstance(values, dict) and set(values) == {"opened"} and "opened" not in r["input"])
    fresh = study(r["input"] | values)
    check(all(fresh[k] == v for k, v in r.items() if k != "input"), "Изменился исходный план")
    return fresh
