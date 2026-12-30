# Как проверить энергию при сжатии окружностей

[Исследование 105](../research/105-escape.md) · [Примеры](../examples/escape/) · [Сценарий](../examples/workflow/escape.toml) · [Независимый расчёт](../reports/escape/controls.json) · [Теоремы Lean](../PhysicsCAS/Escape.lean)

`escape` проверяет, может ли отрицательная энергия Казимира увести радиусы из потенциальной ямы при постоянном объёме. Переменные $h_i$ равны логарифмам радиусов за вычетом их среднего. Должно выполняться $\sum h_i=0$. В принятой нормировке отрицательный вклад равен

$$
-F_{n,p}(h)=-\sum_{m\in\mathbb Z^n\setminus\{0\}}
\left(\sum_i m_i^2 e^{2h_i}\right)^{-p/2}.
$$

В четырёх некомпактных измерениях для свободного периодического безмассового бозона $p=n+4$. Для другой положительной целой разности $p-n$ работает тот же математический тест. Проверка относится к заданному потенциалу на всей гиперплоскости. У физической модели может быть ограниченная область применимости.

## Одинаковая добавка для всех радиусов

~~~toml
mode = "threshold"
n = 20
power = 24
rate = 24
cut = 192
price = "201/100"
~~~

В [этом примере](../examples/escape/demo.toml) к отрицательному вкладу прибавляем $A\sum_i e^{-q h_i}$. Здесь `n` — число окружностей от 2 до 64, `power` — целое $n<p\le n+64$, `rate` — $q>0$, `price` — $A\ge0$. Дроби записывайте строками. Целое `cut` от $\max(16,n)$ до 512 ограничивает квадрат длины в явной части ряда. Остаток оценивается сверху.

~~~sh
uv run --locked python -m physics_cas escape examples/escape/demo.toml --json build/escape-demo.json --emit build/escape-demo.lean
uv run --locked python -m physics_cas escape --audit build/escape-demo.json
uv run --locked python -m physics_cas escape --resume reports/escape/demo.json --read examples/escape/near.toml
uv run --locked python -m physics_cas escape --resume reports/escape/near.json --read examples/escape/deep.toml
~~~

Ответы `minimum`, `open` и снова `minimum` относятся к трём расчётам. Сначала берём $A=2{,}01$, потом $A=2{,}0099604$ с тем же числом слоёв. В последнем расчёте берём 512 слоёв. Этого хватает, чтобы верхняя граница требуемого коэффициента оказалась ниже заданной цены.

| Статус | Что установлено |
|---|---|
| `escape` | На указанном луче энергия стремится к $-\infty$. Полином любой конечной степени по $h$ этого не изменит |
| `confined` | Энергия стремится к $+\infty$ при любом уходе на бесконечность |
| `minimum` | При $q=p$ равные радиусы дают глобальный минимум суммы двух вкладов |
| `bounded` | Для разных экспонент доказана нижняя граница. Положение минимума не определено |
| `open` | Текущих оценок или сведений о коэффициентах недостаточно |
| `mixed` | В каталоге есть разные исходы |

При `minimum` добавление неотрицательного полинома сохраняет ограниченность снизу. Если полином стремится к бесконечности, минимум полной энергии достигается, но его положение может сдвинуться. Уход по одному лучу не исключает локальную метастабильную яму.

В `critical` стоит интервал для $F_{n-1,p}(0)/(n-1)$ с **тем же** показателем $p$. В `cube` содержится $F_{n,p}(0)$. В `constant` записан свободный член верхней оценки $F$ при единичном объёме. При $p=n+4$ поля `prefactor` и `physical` дают коэффициент одной периодической вещественной степени свободы и порог с этим коэффициентом в единицах $R_{\rm geom}^{-4}$. Здесь $R_{\rm geom}$ — среднее геометрическое радиусов.

В `faces` для каждой размерности $d$ сохранены явная часть `head`, верхняя граница остатка `tail` и интервал `per_axis` для $F_{d,p}(0)/d$. При `escape` читайте `ray.direction` как $h_i=L\,v_i$ при $L\to+\infty$. Поле `shrinking` считает координаты с $v_i=-1$, то есть самые быстро сжимающиеся окружности.

## Несколько разных экспонент

~~~toml
mode = "powers"
powers = [[12, 1, 2, 3], [2, 14, 3, 1], [2, 5, 17, 1], [1, 0, 3, 15]]
prices = [1, 1, 1, 1]
power = 8
cut = 192
~~~

Каждая строка $u_j$ вносит $A_j\exp(-u_j\cdot h)$. Нужны от 1 до 64 строк одинаковой длины от 2 до 24 и строго положительные `prices`. Коэффициенты `powers` могут быть отрицательными. Числитель и знаменатель каждого такого показателя после сокращения занимают не более 32 бит. К каждой строке можно прибавить собственную константу по всем столбцам.

~~~sh
uv run --locked python -m physics_cas escape examples/escape/corners.toml
uv run --locked python -m physics_cas escape --resume reports/escape/corners.json --read examples/escape/reweighted.toml
uv run --locked python -m physics_cas escape --replay reports/escape/insufficient.json
~~~

В первом [отчёте](../reports/escape/corners.json) откройте `facets[axis]`. Поле `direction` даёт точное направление, `active` перечисляет самые быстро растущие члены. В `mix` записана смесь строк, которая гарантирует скорость `rate` на всей грани. Её значения в вершинах даны в `dual_values`. Нумерация начинается с нуля. При `rate = power` программа ищет как конкретный луч с недостаточной ценой, так и достаточные цены `sufficient`. Невыполнение достаточного условия само по себе не исключает устойчивость.

## Все подмножества одного размера

~~~toml
mode = "flux"
n = 20
size = 2
strength = 2
power = 24
~~~

Режим `flux` рассматривает все подмножества $S$ размера `size` с положительными, возможно разными коэффициентами при $\exp(-q\sum_{i\in S} h_i)$. Параметр `strength` задаёт показатель $q$, не амплитуду. Допустимы $2\le n\le128$, $1\le |S|<n$, $n<p\le n+128$, $q>0$. Список подмножеств не строится. При `strength = critical_power` для ответа нужно знать амплитуды. Для небольшого набора с заданными ценами используйте `powers`.

~~~sh
uv run --locked python -m physics_cas escape examples/escape/twoform.toml
uv run --locked python -m physics_cas escape examples/escape/family.toml
~~~

## Проверка каталога

[Сценарий](../examples/workflow/escape.toml) получает каталог из [twins](twins.md) через [valley](valley.md). На шаге `export` с `via = "escape"` задайте `price`, `cut` и целое `offset` от −8 до 32. В каждой группе $p=n+4$, $q=p+\text{offset}>0$. Вход `source` сохраняется для полного пересчёта. В `groups` профили собраны по числу радиусов с разбивкой `degrees` по степени полинома. Указанный статус проверяет вклад Казимира вместе с экспоненциальной добавкой до включения полинома.

~~~sh
uv run --locked python -m physics_cas escape --replay reports/escape/critical.json
uv run --locked python -m physics_cas escape --resume reports/escape/critical.json --read examples/escape/enough.toml
scripts/escape --replay
~~~

`scripts/escape --replay` воспроизводит все отчёты, рисунок, независимые сравнения и тексты сертификатов. Для проверки в Lean соберите `scripts/lake build PhysicsCAS.Escape` и используйте `--verify` у команды `physics_cas escape`. Отдельный `scripts/escape --verify` проверяет всю серию и обновляет архив. Граница между общей теоремой и проверками чисел описана в [исследовании](../research/105-escape.md#7-что-проверено).
