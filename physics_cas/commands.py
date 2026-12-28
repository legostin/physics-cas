"""Shared CLI catalogue and batch reproducibility checks for versioned reports."""

import argparse
import json
import sys
from importlib import import_module
from pathlib import Path

COMMANDS = {
    "lab": "Потоки, метрики, параметры и законы сохранения",
    "synth": "Синтез моделей из наблюдений",
    "field": "Полевые уравнения и локальные токи",
    "curved": "Совместные решения для метрики и полей",
    "compare": "Выбор измерений для сравнения решений curved",
    "frames": "Замены полей и конформные преобразования",
    "radial": "Восстановление действия по метрике",
    "measure": "Планирование измерений с общей калибровкой",
    "exchange": "Связи между линейными откликами",
    "scaling": "Степенные законы и размерности",
    "universal": "Перенос закона между системами",
    "bridge": "Поиск общего закона в разных переменных",
    "repair": "Минимальные поправки к уравнению",
    "resolve": "Граница различимости эффекта",
    "profile": "Сравнение профилей по интервальным измерениям",
    "transport": "Общая динамика измерительных каналов",
    "feedback": "Направления связи между полями",
    "passive": "Динамика по записям свободного движения",
    "enclose": "Поиск семейств уравнений по интервальным данным",
    "waves": "Связи полей по пространственным модам и сеточным измерениям",
    "calibrate": "Планирование измерений с общими ошибками коэффициентов",
    "orbit": "Симметрии параметров и проверка общего закона источников",
    "levels": "Связи между ускорениями, энергиями состояний и показаниями часов",
    "origin": "Генерация геометрических действий и проверка общих связей",
    "mirror": "Квадратичный отклик симметричных пар радиусов и выбор материалов",
    "tone": "Проверка колебаний по временным рядам с неизвестной фазой и дрейфом",
    "sweep": "Поиск периода и проверка прогноза на отложенной части ряда",
    "budget": "Пределы энергии и отношения масс из кривизны ряда",
    "reciprocity": "Связи вариации констант со свободным падением при неизвестных полях",
    "anchor": "Энергия общего поля по двум разным временным рядам",
    "holdout": "Проверка зафиксированных прогнозов на новых измерениях",
    "hierarchy": "Амплитуда, кривизна и иерархия частот общего поля",
    "alignment": "Поиск связей между спектральными линиями двух приборов",
    "mixing": "Проверка двух нормальных мод при произвольном смешивании",
    "relay": "Перенос сигнала на другие приборы и проверка общего масштаба",
    "predict": "Прогноз для второго прибора по всему семейству траекторий",
    "shield": "Поиск периодических взаимодействий и симметрий копий",
    "vacuum": "Проверка общей шкалы вакуумной энергии по массам и часам",
    "evolve": "Нелинейная динамика периодических полей и проверка сигналов",
    "segment": "Поиск различий между семействами начальных условий",
    "virial": "Связать показания часов и свободного падения без подбора фаз",
    "saddle": "Искать семейства с одинаковым оптическим сигналом и противоположными прогнозами ускорений",
    "assay": "Искать составы, различающие знак связи при неизвестных движении полей и ядерных коэффициентах",
    "torus": "Выводить периодические массовые и калибровочные отклики из радиусов тора",
    "casimir": "Ограничивать квантовую поправку к массам по полному спектру на торе",
    "radiative": "Поиск геометрий с квантовым источником масс",
    "coherence": "Общий отклик при неизвестных амплитудах источников",
    "revise": "Пересмотр опровергнутой модели через функцию состояний",
    "campaign": "Выбор совместных измерений и разделение прогнозов",
    "latent": "Поиск скрытых общих механизмов и прогноз отложенных измерений",
    "intensity": "Поиск и восстановление законов по суммарным интенсивностям",
    "amplitude": "Синтез амплитуд рассеяния и проверка связи с гравитацией",
    "resilient": "Выбор моделей и опытов при возможном отказе целых серий",
    "collision": "Выбор встречных волн и поиск взаимодействий по задержкам импульсов",
    "hidden": "Поиск скрытых взаимодействий и проверка причинности на слабых полях",
    "polar": "Выбор поперечных измерений и восстановление отклика",
    "atlas": "Общее действие по семействам геометрий и границы скорости волн",
    "causality": "Световой конус, скорости связанных полей и проверка метрики",
    "extend": "Синтез действия на семействах фонов и проверка возмущений",
    "uplift": "Синтез пятимерного действия и проверка тороидальных расширений",
    "channels": "Восстановление связанных полей по спектру и прогноз полных потоков",
    "duality": "Поиск точных преобразований между волновыми уравнениями",
    "index": "Поиск смеси источников и неизвестной функции отклика",
    "implicit": "Поиск неявных полиномиальных законов по интервальным данным",
    "tube": "Синтез действия по геометрии цилиндра и прогноз отклика",
    "optics": "Проверка общей геометрии скалярных и электромагнитных волн",
    "scatter": "Восстановление слоёв по потокам отражённой и прошедшей волны",
    "power": "Сравнение спектров с потерями и неизвестной калибровкой",
    "response": "Сопоставление моделей через наблюдаемый отклик",
    "workflow": "Сценарии исследований с проверкой промежуточных результатов",
    "drive": "Поиск скрытых полей при неизвестной форме силы",
}
# The first release of the synthesis report predates the short CLI spelling.
FORMATS = {f"physics-cas/{'synthesis' if name == 'synth' else name}/1": name for name in COMMANDS}


def help_text():
    descriptions = COMMANDS | {"replay": "Повторный расчёт одного или нескольких отчётов JSON"}
    return "\n".join(
        [
            "Режимы работы",
            *(f"  {k:12} {v}" for k, v in descriptions.items()),
            "",
            "Справка по режиму    python -m physics_cas drive --help",
        ]
    )


def engine(name):
    if name not in COMMANDS:
        raise ValueError("Неизвестный режим")
    return import_module("." + name, __package__)


def replay_one(path):
    """Dispatch only known schema versions. Summary tables are not solver reports."""
    row = {"path": str(path), "ok": False}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        schema = data.get("format") if isinstance(data, dict) else None
        if not isinstance(schema, str) or schema not in FORMATS:
            raise ValueError("Нужен отчёт с поддерживаемым полем format")
        name = FORMATS[schema]
        row.update(command=name, format=schema)
        engine(name).replay(path)
        row["ok"] = True
    except (
        OSError,
        ValueError,
        TypeError,
        LookupError,
        ArithmeticError,
        RuntimeError,
        AttributeError,
    ) as exc:
        row["error"] = str(exc) or type(exc).__name__
    return row


def replay_many(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas replay",
        description="Пересчитать отчёты по полю format и сверить с сохранёнными результатами",
    )
    parser.add_argument("reports", type=Path, nargs="+", metavar="FILE.json")
    parser.add_argument("--json", action="store_true", help="Вывести массив результатов в JSON")
    args = parser.parse_args(argv)
    rows = []
    for path in args.reports:
        r = replay_one(path)
        rows.append(r)
        if not args.json:
            if r["ok"]:
                print("REPRODUCED", r["command"], path, flush=True)
            else:
                print("FAILED", path, "•", r["error"], file=sys.stderr)
    if args.json:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
    return int(not all(r["ok"] for r in rows))
