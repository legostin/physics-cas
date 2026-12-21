"""Finite, deterministic model generation from explicit integer choices."""

import re
from itertools import product
from math import prod

from .expressions import symbols

SLOT = re.compile(r"\{([a-zA-Z][a-zA-Z0-9_]*)\}")


def expand(models):
    out = {}
    generated = {}
    for name, spec in models:
        if not isinstance(spec, dict) or "vary" not in spec:
            if name in out:
                raise ValueError("Совпали имена моделей")
            out[name] = spec
            continue
        vary = spec["vary"]
        if not isinstance(vary, dict) or not vary:
            raise ValueError("Укажите таблицу целых значений vary")
        axes = sorted(vary)
        symbols(axes)
        for values in vary.values():
            if (
                not isinstance(values, list)
                or not values
                or any(type(v) is not int or abs(v) > 12 for v in values)
                or len(set(values)) != len(values)
            ):
                raise ValueError("Для vary нужны различные целые от -12 до 12")
        if prod(map(len, vary.values())) > 24:
            raise ValueError("Слишком много вариантов модели")
        for vals in product(*(vary[k] for k in axes)):
            params = dict(zip(axes, vals, strict=True))
            key = name + "".join(f"_{k}_{'m' if v < 0 else 'p'}{abs(v)}" for k, v in params.items())
            if key in out:
                raise ValueError("Совпали имена моделей")
            used = set()
            body = substitute({k: v for k, v in spec.items() if k != "vary"}, params, used)
            if used != set(axes):
                raise ValueError("Не все переменные vary входят в шаблон")
            out[key] = body
            generated[key] = {"source": name, "integers": params, "model": body}
    if len(out) > 24:
        raise ValueError("Допустимо до 24 моделей после раскрытия vary")
    symbols(list(out))
    return sorted(out.items()), generated


def substitute(value, params, used):
    if isinstance(value, dict):
        return {k: substitute(x, params, used) for k, x in value.items()}
    if isinstance(value, list):
        return [substitute(x, params, used) for x in value]
    if not isinstance(value, str):
        return value

    def replace(match):
        k = match[1]
        if k not in params:
            raise ValueError("Неизвестная переменная шаблона " + k)
        used.add(k)
        return f"({params[k]})"

    return SLOT.sub(replace, value)
