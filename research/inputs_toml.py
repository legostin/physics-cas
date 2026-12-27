"""Serialize the small typed input tables used by research workflows."""

import json
import re
import tomllib


def key(k):
    if not isinstance(k, str) or not re.fullmatch("[A-Za-z_0-9-]+", k):
        raise ValueError(k)
    return k


def inline(v):
    if isinstance(v, dict):
        return "{ " + ", ".join(f"{key(k)} = {inline(x)}" for k, x in v.items()) + " }"
    if isinstance(v, list):
        return "[" + ", ".join(map(inline, v)) + "]"
    if isinstance(v, (bool, str, int)):
        return json.dumps(v)
    raise TypeError(v)


def section(record, path=()):
    lines = ["[" + ".".join(path) + "]"] if path else []
    children = []
    for name, value in record.items():
        if isinstance(value, dict):
            children.append(section(value, (*path, key(name))))
        else:
            lines.append(f"{key(name)} = {inline(value)}")
    return "\n\n".join(x for x in ("\n".join(lines), *children) if x)


def write(folder, models):
    folder.mkdir(exist_ok=True, parents=True)
    for name, model in models.items():
        data = section(model) + "\n"
        if tomllib.loads(data) != model:
            raise ValueError(name)
        (folder / (key(name) + ".toml")).write_text(data)
