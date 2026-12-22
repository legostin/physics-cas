"""Project independent local null experiments before linking their radii."""

from copy import deepcopy

from . import lab, resolve
from .profile_models import check, read


def compile_data(spec, saved=None):
    check(isinstance(spec, dict))
    raw = deepcopy(spec)
    sources = {}
    for part in ("data", "tests"):
        check(isinstance(raw.get(part, []), list))
        for row in raw.get(part, []):
            check(isinstance(row, list) and len(row) >= 4)
            name, _, entry = row[:3]
            if not isinstance(entry, dict):
                continue
            check(set(entry) == {"effect", "local"} and len(sources) < 16)
            local = entry["local"]
            check(
                isinstance(local, dict) and not local.get("probes"),
                "У локального опыта не должно быть будущих проб",
            )
            if saved is None:
                result = resolve.study(local)
            else:
                result = resolve.audit(saved["sources"][name])
                check(lab.encode(result["input"]) == lab.encode(local))
            effect = entry["effect"]
            check(
                effect in result["effects"], "Проверьте эффект и совместимость локальных измерений"
            )
            span = result["effects"][effect]["prior"]["range"]
            check(span is not None, "Нужен конечный интервал локального эффекта")
            row[2] = span
            sources[name] = result
    return read(raw), sources
