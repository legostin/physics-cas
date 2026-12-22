# Воспроизводимый сценарий исследования

[Реализация](../physics_cas/workflow.py) · [Примеры](../examples/workflow/) · [Самодостаточные отчёты](../reports/workflow/) · [Тесты](../tests/test_workflow.py)

`workflow` связывает поиск, очередное измерение и передачу модели в другой режим. Промежуточный отчёт можно сохранить до получения контрольных данных. При продолжении программа пересчитает все сохранённые шаги, сравнит входы, критерии и результаты и только затем прочитает следующий файл.

## Опыт в два этапа

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/fields.toml --through invariants --json build/before.json
uv run --locked python -m physics_cas workflow examples/workflow/fields.toml --resume build/before.json --json build/after.json
uv run --locked python -m physics_cas replay build/after.json
~~~

В [сценарии](../examples/workflow/fields.toml) `seed` выбирает опыт. Шаг `fit` получает ответ и записывает прогноз нескольких траекторий. От `fit` отходят две ветви. В первой `invariants` ищет законы сохранения выбранного примера на моде $q=3$. Во второй `checked` читает контрольные траектории и сверяет их с прогнозом `fit`. Файл `hidden.toml` при первом запуске может отсутствовать.

При старте с `--resume` повторно нужны файлы пройденных шагов. Сверяется содержимое TOML после разбора, изменения комментариев и путей при тех же данных допустимы. Для независимой проверки итогового JSON исходные файлы уже не нужны. Сценарий сохраняет разобранные входы и результаты, включая все переданные измерения. Перед публикацией учитывайте это.

Совпадение с сохранённой копией защищает от незамеченной смены условий между запусками. Оно не удостоверяет дату, авторство и происхождение измерений. Для слепого эксперимента опубликуйте или передайте независимому проверяющему исходный отчёт до раскрытия контроля.

## Свой сценарий

Сохраните как `examples/workflow/my-run.toml` или измените путь к исходному файлу.

~~~toml
[[steps]]
name = "matrix"
run = "feedback"
file = "../feedback/exact.toml"

[[steps]]
name = "free"
export = "matrix"
[steps.expect]
status = "SYMBOLIC"
"search.functional_rank" = 2
~~~

Сценарий содержит до 64 последовательных шагов с разными именами. Ссылки разрешены на любой более ранний шаг. Относительные пути отсчитываются от файла сценария. У шага ровно одна операция.

| Операция | Вход | Результат |
|---|---|---|
| `run` | Имя режима и `file` с его TOML | Обычный отчёт режима |
| `observe` | Имя предыдущего шага и `file` с новыми данными | Новый отчёт по правилам исходного режима |
| `join` | Имена рассчитанных моделей и `file` с условиями регистрации | План измерений [response](response.md) или [power](power.md) |
| `export` | Имя предыдущего шага и параметры передачи | Отчёт следующего режима, рассчитанный по выведенной модели |

`steps.expect` задаёт необязательные точные равенства. Путь в кавычках разделяется точками, индекс списка считается от нуля. Например, `"plan.selected" = ["edge", "fine", "high"]`. Строка `"2"` отличается от числа `2`. Первое нарушение останавливает сценарий с ненулевым кодом. Без явного критерия научный результат `unresolved` или исключение гипотезы могут быть корректными результатами вычисления.

## Поддерживаемые передачи

| Первый режим | Файл для `observe` | Действие `export` |
|---|---|---|
| [scatter](scatter.md) | `opened` с выбранными показаниями | `file` задаёт профиль, область, скорость и прямой или обратный вес для `field` |
| [field](field.md) | — | Самостоятельный расчёт или заключительный шаг |
| [power](power.md) | `opened` с выбранными показаниями | Только сравнение и измерение |
| [response](response.md) | `opened` с выбранными измерениями | Только сравнение и измерение |
| [waves](waves.md) | `opened` либо `observed` | `mode = "3"` передаёт в `lab` непрерывный поток представителя при положительном $q$, без сеточных поправок |
| [feedback](feedback.md) | Список `readings` | В `lab` уходит свободная динамика при однозначно восстановленной внутренней матрице |
| [scaling](scaling.md) | Список `readings` | `index` и `axis` задают касательный поток для `lab`. Его параметр не обязательно физическое время |
| [bridge](bridge.md) | Список `readings` | `index`, `domains` и логический `circular` задают интерпретацию центральной силы. В `lab` передаются формулы после обратной подстановки |
| [enclose](enclose.md) | Файл измерения как для `--read` | `file` с планом нового опыта передаёт проверенные примеры в `drive` |
| [drive](drive.md) | Таблица `data` | `file` с планом нового опыта, при необходимости `group`, передаёт найденные действия в новый запуск `drive` |
| [repair](repair.md), [passive](passive.md) | Список `readings` | Только исследование и измерение |
| [lab](lab.md) | — | Самостоятельный расчёт или заключительный шаг |

`readings` — массив строк в синтаксисе соответствующего режима, например `readings = ["next=1/2"]`. Индексы формул начинаются с нуля. Передача представителя не распространяет выводы о нём на всё исходное семейство. В [опыте с посредниками](../examples/workflow/mediators.toml) новый запуск `drive` получает синтезированные модели, а исходные показания остаются в обучающем шаге.

В [сценарии 043](../examples/workflow/scatter.toml) первый шаг восстанавливает профили. От него независимо открываются два набора контрольных измерений. Из ветви `opened` [параметры экспорта](../examples/scatter/direct.toml) выбирают первый внутренний слой `m01` и скорость 2. Шаги `direct` и `dual` передают в `field` плотности действия с весами $Z$ и $1/Z$. В отчёте остаются локальные уравнения и токи. Для их переноса через границу нужны условия согласования.

## Объединение ветвей

[Сценарий 041](../examples/workflow/response.toml) объединяет оператор из `waves` и два действия из `lab`. В предыдущих шагах могут также использоваться матричные отчёты `feedback`. Шаг содержит `join = ["gravity", "axion", "hidden"]` и `file = "../response/channels.toml"`. Имена в [таблице условий](../examples/response/channels.toml) должны точно совпадать с именами шагов из `join`. Переопределять `model` или `engine` в этой таблице нельзя. Исходный режим и вход каждой модели берутся из предшествующего отчёта и заново обрабатываются модулем сравнения.

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/response.toml --through plan --json build/plan.json
uv run --locked python -m physics_cas workflow examples/workflow/response.toml --resume build/plan.json --json build/comparison.json
uv run --locked python -m physics_cas workflow --replay build/comparison.json --extract opened --json build/observed.json
~~~

Две ветви `opened` и `reverse` независимо применяют разные наборы контрольных данных к одному и тому же плану. В [исследовании](../research/041-response.md) это проверка чувствительности к тому, какая модель породила показания. Повтор этого сценария входит в `scripts/response --replay`.

### Прибор с потерей фазы

В [сценарии 042](../examples/workflow/power.toml) укажите `via = "power"` на шаге `join`. Этот режим принимает только лагранжианы из `lab`. [Условия опыта](../examples/power/ports.toml) задают потери, форму связи с источником, калибровку и доступные измерения. В `expect` можно зафиксировать и выбор частот, и веса найденной комбинации показаний. Если `via` опущено, используется `response`. Оба режима можно запустить и самостоятельно через `run`.

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/power.toml --through plan --json build/power-plan.json
uv run --locked python -m physics_cas workflow examples/workflow/power.toml --resume build/power-plan.json --json build/power-test.json
scripts/power --replay
~~~

## Извлечение отдельного результата

~~~sh
uv run --locked python -m physics_cas workflow --replay build/after.json --extract invariants --json build/mode.json
uv run --locked python -m physics_cas lab --replay build/mode.json --verify
scripts/workflow --replay
~~~

`--extract` сохраняет обычный отчёт с его собственным `format`. Lean проверяется средствами соответствующего режима после `scripts/setup`. Сам `workflow` проверяет вычислительную воспроизводимость. [Сценарий регрессии](../scripts/workflow) сравнивает извлечённые отчёты с запусками `lab`, `drive` и `feedback` из трёх исследований.
