"""Eliminate hidden amplitudes against a conservation equation."""

import json

import sympy as sp

from . import lab
from .copy_algebra import check
from .trace_conditions import analyze
from .trace_projection import VALUE, parse

FORMAT = "physics-cas/trace/1"
SCOPE = (
    "Identities over a characteristic zero differential field. E k=0, D k=speed, "
    "D w=growth*w, guard and w nonzero, w*observable=t^power, D t=E flux. "
    "Necessary conditions only. A surviving factor is not an existence proof. "
    "A failed bounded search is inconclusive."
)


def projection(m, p):
    a = p.answer
    return {
        "columns": p.monomials,
        "rows": p.rows,
        "rank": p.rank,
        "highest_power": p.tested,
        "polynomial": str(sp.factor(a.polynomial)) if a else None,
        "multipliers": dict(zip(m.names, map(str, a.multipliers), strict=True)) if a else {},
    }


def study(data):
    m = parse(data)
    q = analyze(m)
    row = {
        "format": FORMAT,
        "scope": SCOPE,
        "input": data,
        "status": q.status,
        "mode": q.mode,
        "hidden_degree": m.degree,
        "order": m.order,
        "power": m.power,
        "flux": projection(m, q.flux),
        "observable": projection(m, q.observable),
    }
    if q.mode == "limit":
        return row
    row.update(
        exceptions=str(q.exceptional),
        conditions=[
            {
                "factor": str(h.polynomial),
                "reason": h.kind,
                "witness": list(map(str, h.witness)) if h.kind == "regular" else [str(h.witness)],
            }
            for h in q.conditions
        ],
    )
    if q.mode == "trace":
        c = sp.Poly(q.flux.answer.polynomial, VALUE).nth(q.index)
        row.update(
            flux_index=q.index,
            flux_coefficient=str(sp.factor(c)),
            content=str(sp.factor(q.content)),
            survivors=str(q.survives),
            branches=[
                {
                    "factor": str(b.polynomial),
                    "multiplicity": b.multiplicity,
                    "derivative": str(b.derivative),
                    "result": b.kind,
                    "witness": list(map(str, b.certificate)),
                }
                for b in q.branches
            ],
        )
    return row


def audit(row):
    check(type(row) is dict and row.get("format") == FORMAT)
    try:
        expected = study(row["input"])
        check(lab.encode(expected) == lab.encode(row), "Изменён ответ или сертификат trace")
    except (LookupError, AttributeError, TypeError, ArithmeticError) as exc:
        raise ValueError("Ошибка структуры отчёта") from exc
    return row


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(row, extra):
    data = audit(row)["input"]
    check(
        type(extra) is dict
        and extra
        and extra.keys()
        <= {
            "speed",
            "growth",
            "guard",
            "flux",
            "observable",
            "equations",
            "power",
            "degree",
            "order",
        }
    )
    return study(data | extra)


def summary(row):
    print("Уравнение для потока", row["flux"]["polynomial"] or "не найдено")
    print("Уравнение для наблюдаемой", row["observable"]["polynomial"] or "не найдено")
    for b in row.get("branches", []):
        print("Исключена" if b["result"] == "removed" else "Остаётся", b["factor"], "= 0")
    if row.get("exceptions", "1") != "1":
        print("Отдельно остаются стационарные значения", row["exceptions"], "= 0")
    print(
        {
            "excluded": "Система несовместима в заданной области.",
            "exceptional": "Остаются только особые значения. Существование не установлено.",
            "restricted": "Исключена часть ветвей. Существование не установлено.",
            "open": "Проверка оставила все ветви. Существование не установлено.",
            "unresolved": "С заданными ограничениями получить вывод не удалось.",
        }[row["status"]]
    )


def main(argv):
    from . import spectral_cli, trace_lean

    return spectral_cli.main(
        argv,
        "trace",
        "Проверить совместимость скрытых переменных с законом сохранения",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=trace_lean,
    )
