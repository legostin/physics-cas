# Physics CAS

[English guide](docs/english.md) · [Синтез моделей](docs/synthesis.md) · [Программа](RESEARCH.md) · [Исследования](research/) · [Решённые задачи](solved/) · [Модели и доказательства](examples/) · [Отчёты](reports/)

Исследовательская платформа для поиска законов сохранения, симметрий и
параметров физических моделей. [Поиск неявных уравнений](docs/implicit.md)
строит обе стороны закона по интервальным данным. Для некоторых классов
с заданными пределами он проверяет все целые показатели без ограничения степени.
[Режим causality](docs/causality.md) проверяет скорости связанных полей
и восстанавливает магнитный источник по сферической метрике.
[Режим extend](docs/extend.md) восстанавливает полиномиальные действия
по значениям и производным на заданных кривых и выбирает измерения,
которые различают оставшиеся варианты.
[Режим uplift](docs/uplift.md) ищет пятимерную теорию для заданных полей
и проверяет, допускает ли геометрия дополнительные компактные измерения.
[Режим channels](docs/channels.md) восстанавливает общую матрицу двух полей
по собственным значениям и ищет связи между измеряемыми потоками.
[Режим duality](docs/duality.md) находит точные замены координат между
волновыми уравнениями и проверяет перенос частот и рассеяния.
[Режим index](docs/index.md) ищет смесь источников и общую для нескольких
экспериментов функцию отклика с учётом погрешностей калибровки.
[Режим tube](docs/tube.md) восстанавливает
связь скалярного и электромагнитного полей по геометрии цилиндра и проверяет
прогноз при изменении силы поля.
[Режим optics](docs/optics.md) проверяет,
объясняет ли одна геометрия измерения разных полей, и ищет поправки
к уравнениям электромагнитной волны при ошибках в исходных данных.
[Обратное рассеяние](docs/scatter.md)
восстанавливает конкурирующие модели слоистой среды по измерениям мощности
и подбирает пробу, которая различает их с учётом погрешности.
[Анализ спектров](docs/power.md) подбирает
частоты и ищет формулу, которая различает модели даже при неизвестном
усилении датчика и потере фазы. [Сравнение откликов](docs/response.md)
проверяет, какие теории различимы заданным прибором, и выбирает совместные
измерения при неизвестных параметрах. [Сценарии исследований](docs/workflow.md)
связывают несколько режимов, сохраняют прогноз до измерения и проверяют
результат на новых данных. [Режим waves](docs/waves.md) ищет пространственные
уравнения и проверяет, какие связи сохраняются при смене сетки.
[Режим enclose](docs/enclose.md) ищет
семейства уравнений по неполным данным с погрешностями и проверяет их
по новым измерениям. [Режим drive](docs/drive.md) восстанавливает
кандидатов со скрытым полем при неизвестной форме силы и выбирает опыт,
который поможет их различить. [Режим passive](docs/passive.md) ищет
закономерности во временных рядах при неизвестном начальном состоянии,
проверяет прогнозы и строит конкурирующие модели со скрытым полем.
[Режим feedback](docs/feedback.md) восстанавливает
возможные направления связи между полями, выбирает следующий эксперимент
и передаёт найденные уравнения в поиск интегралов. [Режим transport](docs/transport.md) ищет
общую динамику по наблюдениям разных приборов и находит причину противоречия
между ними. [Режим profile](docs/profile.md) по измерениям
выбирает допустимые формы неизвестной функции, проверяет прогноз на скрытой
точке и выделяет наблюдения, исключающие гипотезу. [Режим resolve](docs/resolve.md) находит
комбинации показаний, устраняющие помехи, и рассчитывает, какой эффект
может пропустить группа измерений. [Режим repair](docs/repair.md) восстанавливает
пропущенные члены уравнения и выбирает опыт, различающий оставшиеся формулы.
[Режим bridge](docs/bridge.md) ищет общий
закон у систем с разными исходными величинами и передаёт найденную силу
в лабораторию для поиска интегралов. [Режим universal](docs/universal.md)
проверяет, переносится ли найденная формула с тем же коэффициентом на
другие системы, и находит предел совместимости для целого класса функций.
[Режим scaling](docs/scaling.md) строит формулы
по таблице измерений и размерностям, выбирает следующую проверку и передаёт
выбранную зависимость в лабораторию. [Режим synth](docs/synthesis.md) восстанавливает
законы из библиотеки слагаемых, наблюдений и физических ограничений.
В [режиме lab](docs/lab.md) можно задать
автономную систему произвольного конечного размера или метрику, вывести
уравнения движения и подобрать коэффициенты из условий на динамику и кривизну.
[Вариационный модуль](docs/action.md) связывает эти уравнения с лагранжианом,
зарядами Нётер и их скобками Пуассона.
[Режим field](docs/field.md) выводит уравнения динамических полей, подбирает
действие по калибровочным симметриям и ищет локальные законы сохранения.
[Режим curved](docs/curved.md) совместно подбирает геометрию, электромагнитное
и скалярное поля, а также коэффициенты их взаимодействия с гравитацией.
[Режим compare](docs/compare.md) ищет измерения, которые различают эти
решения, и показывает, какие параметры остаются неразличимыми.
[Режим frames](docs/frames.md) проверяет, можно ли перевести одно действие
в другое заменой скалярного поля и масштабированием метрики.
[Режим radial](docs/radial.md) восстанавливает взаимодействия из локальной
геометрии и проверяет их предсказания на других данных.
[Режим measure](docs/measure.md) выбирает следующие измерения с учётом
погрешностей и общей калибровки, затем уточняет гипотезы по показаниям.
[Совместный поиск](docs/joint.md) восстанавливает несколько параметров,
ищет ограниченные данными комбинации и проверяет упрощённые уравнения.
[Сравнение семейств](docs/families.md) подбирает измерения, которые различают
конкурирующие законы даже после независимой подгонки параметров.
[Последовательный поиск](docs/adaptive.md) создаёт варианты уравнений из
шаблона и выбирает следующую пробу по предыдущим показаниям.
[Режим exchange](docs/exchange.md) выводит связи между показаниями разных
приборов и проверяет, допускают ли они один общий механизм отклика.
[Модель состава вещества](docs/matter.md) восстанавливает минимальное
число скалярных вкладов для двух источников и ищет опыты, способные
исключить объяснение с одним полем.
[Поиск по нескольким источникам](docs/network.md) проверяет совместимость
наблюдений с общими поправками на состав и находит комбинации показаний,
которые можно предсказать для нового источника.
[Поиск взаимодействий](docs/mediators.md) порождает скалярные и векторные
связи, ищет скрытые компенсации и проверяет, какие измерения способны
ограничить их при неопределённом составе источников.
[Режим currents](docs/currents.md) выводит допустимые заряды частиц,
сравнивает их проявления в веществе и вычисляет интервалы параметров,
при которых дополнительные силы согласуются с измерениями.
[Режим spectra](docs/spectra.md) выводит массы полей и дальности сил из
действия, подбирает параметры точной компенсации и выбирает расстояния
для её проверки.
[Режим layered](docs/layered.md) работает с показаниями для слоистых тел.
Он учитывает неизвестный сдвиг прибора и строит численное доказательство
ограничения на изменение силы.
[Режим mixtures](docs/mixtures.md) подбирает спектр по всем измерениям,
проверяет гипотезы на непрерывном диапазоне дальностей и находит
минимальное отталкивание, которое могло бы скрыть заданное притяжение.
[Режим transfer](docs/transfer.md) переносит модель в другую установку,
пересчитывает силу для новых материалов и проверяет предсказания без
повторной подгонки связей.
[Режим portals](docs/portals.md) ищет единый набор связей в действии по
показаниям нескольких установок. Он учитывает смешивание полей,
неизвестное усиление и дрейф каждого прибора.
[Режим structure](docs/structure.md) по матрицам статического отклика
подбирает число полей, знаки, массы и связи. Он проверяет, может ли
экспоненциальный множитель отличаться от суммы полюсов на новом измерении.
[Режим probes](docs/probes.md) восстанавливает общие полюса по отдельным
парам источников с учётом ошибок приборов. Для двух формфакторов он
проверяет связи через интеграл или производные и показывает, на каких
измерениях прогноз перестаёт работать.
[Режим relations](docs/relations.md) строит связи между двумя неизвестными
функциями из масштабирований и средних. Он проверяет гипотезы на всём классе
убывающих выпуклых кривых с заданной нормировкой и конечным наклоном,
выбирает различающие измерения и проверяет новые данные с повторным
подбором параметров и без него.
[Режимы continuation и kernel](docs/continuation.md) проверяют равенство
на всём интервале, строят ядро усреднения по порогам и наклонам и показывают,
какие измерения позволяют различить прогнозы.

Для механики на прямой и плоскости с контролем размерностей задайте
силу и максимальную степень полинома. Программа ищет базис
сохраняющихся полиномов по координатам и скоростям или импульсам с точностью
до констант. По запросу Lean 4 с Physlib и Mathlib проверяет весь базис.

Например, в [задаче Кеплера](examples/kepler.toml) на входе только две
компоненты силы, обратный радиус и степень 3. Из 55 мономов программа
находит энергию, момент импульса и обе компоненты вектора Лапласа — Рунге —
Ленца с точностью до постоянных множителей. Функционально независимы три
величины. [Теорема Lean](examples/Kepler.lean) проверяет сохранение всех
четырёх на интервале без столкновений.

## Быстрый старт

Для символьного поиска нужен [uv](https://docs.astral.sh/uv/). Python 3.12
и зависимости выбираются по файлам проекта.

~~~sh
git clone https://github.com/legostin/physics-cas.git
cd physics-cas
uv run --locked python -m physics_cas examples/kepler.toml
~~~

Для поиска особых значений коэффициента укажите его имя после `--vary`.
Другие примеры можно запускать из того же каталога.

~~~sh
uv run --locked python -m physics_cas examples/fields.toml --vary magnetic
uv run --locked python -m physics_cas examples/quartic_family.toml --vary b
uv run --locked python -m physics_cas examples/central.toml
uv run --locked python -m physics_cas examples/central.toml --momenta
uv run --locked python -m physics_cas examples/duffing.toml
uv run --locked python -m physics_cas examples/drag.toml
~~~

## Как различить силы по расстоянию

~~~sh
uv run --locked python -m physics_cas exchange examples/spectra/portal.toml
uv run --locked python -m physics_cas exchange examples/spectra/radii.toml
scripts/spectra --replay
uv run --locked python -m physics_cas exchange examples/layered/decca.toml
scripts/layered --replay
uv run --locked python -m physics_cas exchange examples/mixtures/finite.toml
scripts/mixtures --replay
uv run --locked python -m physics_cas exchange examples/transfer/chen.toml
scripts/transfer --replay
uv run --locked python -m physics_cas exchange examples/portals/blind.toml
uv run --locked python -m physics_cas exchange --audit-portals reports/portals/chen.json
scripts/portals --replay
uv run --locked python -m physics_cas exchange examples/structure/nonlocal.toml
scripts/structure --replay
uv run --locked python -m physics_cas exchange examples/probes/pion.toml
scripts/probes --replay
uv run --locked python -m physics_cas exchange examples/relations/recover.toml
uv run --locked python -m physics_cas exchange --audit-relations reports/relations/monopole.json
scripts/relations --replay
uv run --locked python -m physics_cas exchange examples/continuation/recover.toml
uv run --locked python -m physics_cas exchange examples/continuation/physical.toml
scripts/continuation --replay
~~~

В [исследовании 020](research/020-spectra.md) система подбирает действие,
при котором скалярное притяжение и векторное отталкивание компенсируются.
Для двух точечных тел одинакового состава [Lean проверяет](PhysicsCAS/Spectra.lean),
почему при известном фоне и одной векторной массе точного совпадения
на трёх расстояниях достаточно для совпадения на всех. [Руководство](docs/spectra.md)
показывает, как учитывать погрешности и общую калибровку.

В [исследовании 021](research/021-layered.md) система выбирает четыре
из 17 зазоров по опубликованным измерениям для сферы и пластины.
[Lean проверяет численный предел](examples/layered/decca.lean) на перепад
дополнительного давления при заданных допусках и свободном общем сдвиге.
Для собственного опыта задайте [таблицу измерений и толщины слоёв](docs/layered.md).

В [исследовании 022](research/022-mixtures.md) программа строит конкретные
спектры, совместимые со всеми 17 показаниями. Для дальностей 30–500 нм
и гипотетического скрытого перепада 40 мПа [Lean проверяет](examples/mixtures/finite.lean)
необходимую величину отталкивания и существование двухмодовой модели.
Нулевая дополнительная сила также согласуется с этими показаниями.

В [исследовании 023](research/023-transfer.md) та же модель проверяется по
разности сил над золотом и кремнием. Система нашла четыре зазора,
на которых можно устранить два скалярных вклада и общий сдвиг.
[Lean проверяет](examples/transfer/chen.lean) необходимое условие
совместимости двух опытов при заданных допусках и нейтронной векторной связи.

В [исследовании 024](research/024-portals.md) программа восстанавливает
связи $2:-3:1$ на синтетических данных. Для двух опубликованных опытов
она проверяет, можно ли согласовать с измерениями заданный скрытый сигнал.
Найденный пример требует огромной компенсации фоном. При ограничении
на изменение этого фона [Lean проверяет противоречие](examples/portals/cap.lean)
для выбранного семейства взаимодействий после компиляции условий.

В [исследовании 025](research/025-structure.md) шесть синтетических
откликов можно точно описать шестью полюсами. На седьмой точке все
такие локальные модели предсказывают отрицательный знак даже при
допуске 1%. [Альтернатива с экспонентой](reports/structure/nonlocal.json)
восстанавливает положительный отклик. В другом примере программа разделяет
безмассовые вклады по связи с массой и зарядом.

В [исследовании 026](research/026-probes.md) система сопоставляет
электромагнитный формфактор пиона с решёточной аппроксимацией его
гравитационного формфактора. Найденная формула проходит отложенную точку
Jefferson Lab и не проходит проверку по зарядовому радиусу NA7.
[Граница в Lean](examples/probes/pion.lean) объясняет, почему сдвиг масс
в выбранном диапазоне не спасает эту формулу.

В [исследовании 027](research/027-relations.md) из 27 связей между
формфакторами остаётся одна при выборе монопольной аппроксимации и
проверке её в четырёх точках и в нуле. [Дополнительные данные DESY](reports/relations/comparison.svg)
исключают её при выбранных допусках. При переходе к конформному разложению
даже после уплотнения сетки остаются три возможности.

В [исследовании 028](research/028-continuation.md) на всём интервале
совместимы две из них. В отдельном опыте при физической массе пиона
система построила ядро четвёртой степени. [Lean](PhysicsCAS/Continuation.lean)
проверил минимальность степени при заданных условиях на ядро и наклоны.
[Сравнение прогнозов](reports/continuation/comparison.svg) показывает,
что разделение с однополюсной моделью зависит от обеих точек DESY.

## Как перейти от частиц к свободному падению

~~~sh
uv run --locked python -m physics_cas exchange examples/currents/singlets.toml
uv run --locked python -m physics_cas exchange examples/currents/binding.toml
scripts/currents --replay
~~~

В [исследовании 019](research/019-currents.md) система находит два набора
зарядов правых нейтрино, которые дают одинаковый векторный заряд нейтрального
атома. Она различает их по разрешённым взаимодействиям и проверяет,
как энергия связи ядра влияет на компенсацию сил. В [руководстве](docs/currents.md)
есть минимальная модель из двух частиц и описание проверок Lean.

## Как найти модель по измерениям

~~~sh
uv run --locked python -m physics_cas exchange examples/mediators/recover.toml
uv run --locked python -m physics_cas exchange examples/mediators/robust.toml
scripts/mediators --replay
~~~

В [первом примере](examples/mediators/recover.toml) по четырём искусственным
показаниям программа восстанавливает два взаимодействия и исключает варианты
с меньшим числом активных каналов. В [исследовании 018](research/018-mediators.md)
она находит компенсацию сил, которую пропускают выбранные опыты с веществом
и антиводородом. Два гипотетических сравнения ограничивают силу связи во всём
заданном диапазоне составов. [Руководство](docs/mediators.md) объясняет,
как задать измерения и проверить предложенный закон.

## Как найти предсказуемую комбинацию измерений

~~~sh
uv run --locked python -m physics_cas exchange examples/network/lunar.toml
scripts/network --replay
~~~

В [исследовании 017](research/017-network.md) на входе две предложенные
пробы с Луной и Землёй. По отдельности их отклики могут неограниченно
расти. Программа нашла комбинацию с конечными границами в заданной
двухканальной модели. Нижняя граница зависит от интерпретации данных
лунной лазерной локации. [Пример с тремя источниками](examples/network/three.toml)
показывает, как восстановить пропущенное показание на искусственных данных.

## Как восстановить связи по составу вещества

~~~sh
uv run --locked python -m physics_cas exchange examples/matter/solar.toml
uv run --locked python -m physics_cas exchange examples/matter/alloys.toml
scripts/matter --replay
~~~

В [исследовании 016](research/016-matter.md) программа вычислила,
какие показания атомных часов потребовали бы двух скалярных вкладов,
а какие исключили бы весь рассмотренный класс. На опубликованных данных
по-прежнему допускается нулевой сигнал. [Пример с двумя полями](reports/matter/two.json)
использует вымышленное дополнительное измерение. [Руководство](docs/matter.md)
показывает, как задать составы, сравнить пробы и получить параметры модели.

## Как проверить одну модель в разных опытах

~~~sh
uv run --locked python -m physics_cas exchange examples/exchange/solar.toml
uv run --locked python -m physics_cas exchange examples/exchange/crossed.toml
scripts/exchange --replay
~~~

В [исследовании 015](research/015-exchange.md) программа связала опыты
со свободным падением в полях Земли и Солнца с показаниями атомных часов.
Из найденного равенства исчезли оба неизвестных заряда источников.
Нулевой сигнал остаётся допустимым. На искусственном примере с двумя
разными направлениями отклика программа исключает гипотезу общего
направления. [Руководство](docs/exchange.md) показывает, как скрыть
часть показаний и проверить прогноз по остальным.

## Как выбрать второе измерение по первому

~~~sh
uv run --locked python -m physics_cas measure examples/adaptive/spectrum.toml --bounds
uv run --locked python -m physics_cas measure --follow reports/adaptive/spectrum_half.json --read z35=18
uv run --locked python -m physics_cas measure --follow reports/adaptive/spectrum_half.json --read z35=18 --read z65=23.703
~~~

В [исследовании 014](research/014-adaptive.md) из одного шаблона получены
12 профилей расширения. Пять прошли заданные ограничения по радиальным данным
DESI DR2. При половине исходных допусков на **будущие** измерения для их
различения нужны три заранее выбранные точки. Если вторую точку выбирать по
первому результату, достаточно двух. [Lean](examples/adaptive/spectrum.lean)
проверяет точные пороги для обоих способов выбора. Показания в командах выше
смоделированы. [Руководство](docs/adaptive.md) объясняет границы результата.

## Как отличить одну модель от другой

~~~sh
uv run --locked python -m physics_cas measure examples/families/couplings.toml --bounds
uv run --locked python -m physics_cas measure examples/families/bao.toml --bounds
scripts/families --replay
~~~

В [исследовании 013](research/013-families.md) две модели связи скалярного и
электромагнитного полей согласуются с одними и теми же синтетическими
показаниями геометрии и часов. Программа выбрала два измерения электрического
поля и нашла комбинацию $209E_1-101E_2$, для которой прогнозы расходятся
при любых допустимых параметрах.

Второй пример использует опубликованные радиальные данные DESI DR2.
Из восьми предложенных будущих точек программа выбирает самую устойчивую
тройку для различения трёх заданных профилей расширения. Результат зависит
от выбранных границ ошибок. [Руководство](docs/families.md) показывает,
как задать свои модели и проверить результат в Lean.

## Как найти простейшую совместимую модель

~~~sh
uv run --locked python -m physics_cas measure examples/joint/discovery.toml --bounds
uv run --locked python -m physics_cas measure examples/joint/fall.toml
scripts/joint --replay
~~~

В первом опыте неизвестны начальный градиент скалярного поля и два коэффициента
в уравнении $G_s=-aG-4b$. Программа перебирает варианты отключения каждого
члена. На одном синтетическом наборе простейшей совместимой связью оказалась
экспонента, на другом — линейная функция. В обоих случаях более общая модель
тоже допускается.

Во втором опыте [исследования 012](research/012-joint.md) взяты опубликованные
проверки свободного падения в полях Земли и Солнца. Для выбранных полос ошибок
[Lean проверяет](examples/joint/Solar.lean), при каком отношении скалярных
зарядов источников солнечная полоса впервые сужает совместную область.
Дополнительная сила для объяснения этих данных не требуется.
[Руководство](docs/joint.md) показывает, как задать свои неизвестные и наблюдения.

## Что измерить дальше

~~~sh
uv run --locked python -m physics_cas measure examples/measure/coupling.toml --json build/start.json
uv run --locked python -m physics_cas measure --resume build/start.json --read electric=12661/100000 --json build/updated.json
~~~

В [опыте 011](research/011-measure.md) неизвестен показатель $a$ в связи
$G(s)=4e^{-as}$. После одного синтетического показания геометрии программа
сравнивает три следующих измерения по ширине оставшегося диапазона $a$ в худшем
случае. При заданных ошибках она выбирает электрическое поле. После второго
показания внешний диапазон сужается в 6,6 раза. Если заранее увеличить ошибку
электрического датчика в десять раз, лучше измерить геометрию.

Для [нескольких моделей](examples/measure/modes.toml) можно подобрать план
минимальной стоимости. [Руководство](docs/measure.md) объясняет, когда удаётся
подтвердить оптимальность. Lean проверяет выводы из переданных числовых границ.
Интервалы решений вычисляются в Python.

## Как получить конкурирующие модели из одной метрики

~~~sh
uv run --locked python -m physics_cas radial --infer examples/radial/dyons.json --only balanced --library build/laws.json
uv run --locked python -m physics_cas radial --infer examples/radial/dyons.json --only magnetic --test build/laws.json
~~~

В первом опыте известны только заряды и два ряда статической метрики.
Программа находит два возможных коэффициента при поле Максвелла,
$1+s^4$ и $1/(1+s^4)$. Во втором опыте меняется отношение зарядов.
Первая модель проходит проверку, у второй прогноз расходится с геометрией
в пятом порядке. При `--order 4` обе ещё согласуются с данными.

В [исследовании 010](research/010-radial.md) есть также проверка на точном
решении для дилатонной чёрной дыры. [Руководство](docs/radial.md) показывает,
как задать своё действие формулой или дифференциальными уравнениями.

## Когда два действия описывают одну модель

~~~sh
uv run --locked python -m physics_cas frames --compare examples/compare/dimension.toml --series
uv run --locked python -m physics_cas frames examples/frames/implicit.toml
scripts/frames --replay
~~~

В первом примере у двух моделей совпадает линейный отклик. После приведения
к одной нормировке первые различия в коэффициенте при поле Максвелла
появляются при $s^4$. Во втором примере программа находит точную замену
$x=y+y^2$ и соответствующее преобразование метрики.

Для рациональных коэффициентов действия [проверка](docs/frames.md)
не зависит от глубины разложения в ряд. Она локальна и сохраняет
нормировку электромагнитного потенциала. [Исследование 009](research/009-frames.md)
показывает, когда для точной замены понадобятся трансцендентные функции.

## Как отличить теории с одинаковой геометрией

~~~sh
uv run --locked python -m physics_cas compare examples/compare/hair.toml --json build/compare.json
scripts/compare --replay
# После scripts/setup
uv run --locked python -m physics_cas compare --replay build/compare.json --verify
~~~

У трёх решений совпадают геометрия и квадрат электрического поля. Среди
четырёх заданных величин программа выбирает $F_{\mu\nu}F^{\mu\nu}$ и находит
интервал, на котором одного показания хватает при указанной погрешности.

В [исследовании 008](research/008-response.md) рассмотрен и более строгий
случай, когда совпадают все фоновые поля. По отклику на слабое скалярное
возмущение удаётся определить две комбинации четырёх параметров действия.
Для оставшихся различий программа ищет первый порядок, на котором расходятся
уравнения при пробном смещении. [Руководство](docs/compare.md) описывает
модель ошибок, условия доступности наблюдений и проверку границ в Lean.

## Как поля меняют геометрию

~~~sh
uv run --locked python -m physics_cas curved examples/curved/hair.toml --json build/hair.json
scripts/curved --replay
# После scripts/setup
uv run --locked python -m physics_cas curved --replay build/hair.json --verify
~~~

В [исследовании 007](research/007-curved.md) задано семейство статических
метрик и полей. Из 16 неизвестных коэффициентов программа определяет 14 явно
и выводит два равенства для оставшихся. В частности, скалярное поле
$\varphi=H/(r-s)$ требует множителя $1-\varphi^2/6$ перед членом кривизны.
Полюса целого порядка от двух исключены в этом семействе.

В [руководстве](docs/curved.md) показано, как задать свои функции,
сохранить несколько возможных решений и проверить знаки коэффициентов
на вещественном интервале. Lean проверяет полиномиальные равенства после
символьного расчёта. Устойчивость решений и их эволюция требуют отдельного анализа.

## Как связаны гравитация и взаимодействующие поля

~~~sh
uv run --locked python -m physics_cas field examples/field/wave.toml
uv run --locked python -m physics_cas field examples/field/matter.toml --json build/matter.json
scripts/field --replay
# После scripts/setup
uv run --locked python -m physics_cas field --replay build/matter.json --case 2 --verify
~~~

В [первом опыте](examples/field/wave.toml) из квадратичного базиса найдены
локальные законы сохранения энергии и импульса волны. В [исследовании 006](research/006-source.md)
система ищет допустимый источник для линейных уравнений гравитации.
В библиотеке из девяти тензоров при двух ненулевых взаимодействиях остаётся
один общий источник с точностью до масштаба. Его три сектора имеют одинаковые
веса. Когда взаимодействия отключены, допустимы три независимых источника.

Это контрольный расчёт на плоском фоне без обратного влияния гравитации на материю.
[Руководство](docs/field.md) описывает входной формат, особые параметры и границы проверки Lean.

## Как найти формулу по таблице

~~~sh
uv run --locked python -m physics_cas scaling examples/scaling/orbits.toml
uv run --locked python -m physics_cas scaling examples/scaling/fields.toml
uv run --locked python -m physics_cas scaling examples/scaling/galaxies.toml --sample research/data/sparc_bounds.txt
scripts/scaling --replay
~~~

В [орбитальном опыте](reports/scaling/orbits.json) программа выбирает,
где менять радиус независимо от массы, и восстанавливает третий закон
Кеплера в условных единицах. В [исследовании 029](research/029-scaling.md)
она проверяет 213 связей между двумя ускорениями галактик.
[Сравнение прогнозов](reports/scaling/comparison.svg) показывает, как
меняется результат при требовании согласовать средние и отдельные
наблюдения одним коэффициентом. Форма зависимости на пределе малых
ускорений остаётся открытым вопросом.

## Как проверить перенос на другую систему

~~~sh
uv run --locked python -m physics_cas universal examples/universal/central.toml --json build/source.json
uv run --locked python -m physics_cas universal --transfer build/source.json --target examples/universal/target.toml
uv run --locked python -m physics_cas universal --audit reports/universal/rotation.json
scripts/universal --replay
~~~

На [модельных орбитах](docs/universal.md#первый-запуск) система находит
$v^2=\mu/r$, принимает электрический пример и отвергает осциллятор.
В [исследовании 030](research/030-universal.md) проверяем перенос зависимости
ускорений между галактиками SPARC. Учитываем общую поправку ко всем радиусам
одной галактики. При выбранных допусках одна неубывающая функция совместима
максимум с 95 из 132 галактик. [График](reports/universal/comparison.svg)
показывает чувствительность к допуску и способу калибровки.

## Как найти общий параметр

~~~sh
uv run --locked python -m physics_cas bridge examples/bridge/orbit.toml
uv run --locked python -m physics_cas bridge examples/bridge/binary.toml --radial gravity,electric --export build/pullback.toml
uv run --locked python -m physics_cas lab build/pullback.toml --verify
uv run --locked python -m physics_cas bridge examples/bridge/lines.toml
scripts/bridge --replay
~~~

В [исследовании 031](research/031-bridge.md) заданного заранее столбца
с общей силой уже нет. На модельных орбитах программа восстанавливает
зависимости от масс и зарядов. Для двух подвижных тел проверяет сложение
вкладов, находит четыре интеграла и доказывает их сохранение после
обратной подстановки. На [атомных спектрах](reports/bridge/lines.json)
она проверяет, могут ли масса и переход входить раздельными множителями.
[Руководство](docs/bridge.md) объясняет поиск и границы применимости.

## Как найти недостающие члены уравнения

~~~sh
uv run --locked python -m physics_cas repair examples/repair/orbits.toml --metric u b --export build/flow.toml
uv run --locked python -m physics_cas lab build/flow.toml
uv run --locked python -m physics_cas repair examples/repair/blind.toml --json build/blind.json
uv run --locked python -m physics_cas repair --resume build/blind.json --read DD8.A14=770859195701.8 --read DD8.A15=770859252849.5
scripts/repair --replay
~~~

В [исследовании 032](research/032-repair.md) система по модельным орбитам
массивных частиц восстанавливает три поправки к уравнению движения,
предсказывает движение света и проверяет, допускает ли уравнение единую
функцию метрики. На спектрах водорода и дейтерия она выбирает различающий
опыт до открытия его результата. [График](reports/repair/comparison.svg)
показывает, какие выводы о массе зависят от формы поправки.

## Как различить геометрию и зависимость от состава

~~~sh
uv run --locked python -m physics_cas resolve examples/resolve/shell.toml --json build/shell.json
uv run --locked python -m physics_cas resolve --resume build/shell.json --read low=0.0944 --read wide=0.2744
uv run --locked python -m physics_cas resolve examples/resolve/lunar.toml
scripts/resolve --replay
~~~

В [исследовании 033](research/033-resolve.md) программа выбирает два световых
измерения, которые вместе выявляют заложенное различие между двумя видами
частиц. [График](reports/resolve/comparison.svg) показывает влияние калибровки.
На опубликованных данных лунной локации она находит параметр, который нельзя
ограничить без предположения о переносе лабораторного результата.
[Руководство](docs/resolve.md) объясняет импорт модели с неточными
коэффициентами из `repair` и проверку совместимости всех условий.

## Как проверить форму неизвестной функции

~~~sh
uv run --locked python -m physics_cas profile examples/profile/scalar.toml
uv run --locked python -m physics_cas profile --isolate reports/profile/ngc.json --shape 2 --json build/two.json
uv run --locked python -m physics_cas profile --audit build/two.json
scripts/profile --replay
~~~

[Режим profile](docs/profile.md) объединяет локальные измерения из `resolve`.
В [исследовании 034](research/034-profile.md) он проверяет синтетическую
зависимость от состава на пяти радиусах и сравнивает классы профилей гало
по данным 132 галактик. Для NGC 3109 [две строки](examples/profile/ngc.lean)
дают ту же нижнюю границу допуска, что и вся кривая.
[Сравнение прогнозов](reports/profile/comparison.svg) показывает цену расширения класса.

## Одна траектория по разным измерениям

~~~sh
uv run --locked python -m physics_cas transport examples/transport/orbits.toml
uv run --locked python -m physics_cas transport examples/transport/broken.toml
uv run --locked python -m physics_cas transport --audit reports/transport/bao.json
scripts/transport --replay
~~~

[Руководство](docs/transport.md) показывает, как задать уравнения и формулы
приборов. В [исследовании 035](research/035-transport.md) программа отличает два
орбитальных опыта с одинаковым профилем эффекта. Для данных DESI DR2 она
выводит [два знака параметра замедления](reports/transport/comparison.svg)
при плоской геометрии и заданных границах ошибок. [Lean](examples/transport/bao.lean)
проверяет этот вывод без выбора полинома для истории расширения.

## Как отличить взаимное влияние от общего источника

~~~sh
uv run --locked python -m physics_cas feedback examples/feedback/source.toml --json build/start.json
uv run --locked python -m physics_cas feedback --resume build/start.json --read crossE=-117/16 --read crossG=351/16
scripts/feedback --replay
~~~

В [исследовании 036](research/036-feedback.md) четыре схемы дают одну и ту же
траекторию при общем возбуждении. Два измерения после изменения начального
состояния [оставляют одну схему](reports/feedback/comparison.svg).
В отдельном опыте с точными показаниями система находит нормальные координаты
и [два закона сохранения](examples/feedback/free.lean). Для проверки взята
синтетическая модель возмущений заряженной чёрной дыры. [Руководство](docs/feedback.md)
показывает, как применить поиск к своим уравнениям с двумя или тремя полями.

## Как проверить несколько исследований одной командой

~~~sh
uv run --locked python -m physics_cas --help
uv run --locked python -m physics_cas replay reports/feedback/exact.json reports/passive/opened.json reports/drive/training.json
~~~

`replay` выбирает расчёт для каждого отчёта по полю `format`, повторяет его
по сохранённым входам и сверяет результат. Флаг `--json` выводит массив
результатов в том же порядке. При ошибке проверка продолжается, итоговый
код выхода будет ненулевым. Для сводных таблиц без `format` и проверки
исходных данных используйте сценарий соответствующего исследования.
Для проверки доказательств Lean у каждого режима есть отдельные команды.

## Как проверить модель по скорости волн

~~~sh
uv run --locked python -m physics_cas causality examples/causality/hidden.toml
uv run --locked python -m physics_cas causality examples/causality/recover.toml
scripts/causality --replay
~~~

В [первом примере](docs/causality.md) все три оси проходят проверку.
Система находит [наклонное направление](reports/causality/speeds.svg),
где скорость волны превышает единицу. Во втором примере на входе
только метрика. [Восстановленное действие](reports/causality/recover.json)
даёт допустимые скорости при $r^4>3/10$ в статической области.

В [исследовании 052](research/052-causality.md) выведен критерий существования
причинного источника в классе радиальных абелевых полей с положительной
квадратичной энергией. Применение метода к пятимерной модели из 051
исключает возможность устранить быстрые волны смешиванием таких полей.

## Как найти действия с одинаковыми решениями и разными предсказаниями

~~~sh
uv run --locked python -m physics_cas extend examples/extend/scalars.toml --json build/scalars.json
uv run --locked python -m physics_cas extend --resume build/scalars.json --read examples/extend/mass.toml
scripts/extend --replay
~~~

[Первый пример](docs/extend.md) восстанавливает потенциал двух скалярных
полей и показывает, какое измерение определяет массу поперечной моды.
В [исследовании 051](research/051-extend.md) тот же решатель нашёл два
пятимерных действия для одной геометрии. [Скорости малых волн](reports/extend/cones.svg)
различаются. Условие распространения в пределах светового конуса метрики
исключает обе модели и целый класс их гладких продолжений.

## Как проверить связь электромагнетизма и геометрии

~~~sh
uv run --locked python -m physics_cas uplift examples/uplift/pair.toml
uv run --locked python -m physics_cas uplift examples/uplift/boundary.toml
scripts/uplift --replay
~~~

В [исследовании 050](research/050-uplift.md) система подобрала четыре
набора зарядов, которые определяют 16 коэффициентов пятимерной модели
по её уравнениям. Для двух чёрных дыр с эквивалентными радиальными
волновыми задачами [геометрический тест](reports/uplift/window.svg)
дал разные ответы. [Руководство](docs/uplift.md) объясняет, как изменить
набор полей, задать конкурирующую гипотезу и проверить её в координатах.

## Как восстановить общую модель двух полей

~~~sh
uv run --locked python -m physics_cas channels examples/channels/ambiguous.toml --json build/choices.json
uv run --locked python -m physics_cas channels --resume build/choices.json --read examples/channels/calibrate.toml
scripts/channels --replay
~~~

В [работе 049](research/049-channels.md) система восстановила матрицу
гравитационного и электромагнитного каналов в полиномиальном классе
и вывела [прогноз без фазы](reports/channels/comparison.svg) для двух
горизонтов одинаковой температуры. По потоку при подаче сигнала в один
канал можно вычислить поток при подаче в другой. На каждом шаге приёмник
собирает оба выхода. [Руководство](docs/channels.md) показывает также,
как система подбирает дополнительную калибровку, если моделей несколько.

## Как найти связь двух волновых задач

~~~sh
uv run --locked python -m physics_cas duality examples/duality/blind.toml --verify
uv run --locked python -m physics_cas duality examples/duality/modes.toml --json build/modes.json
uv run --locked python -m physics_cas duality --resume build/modes.json --read examples/duality/probe.toml
scripts/duality --replay
~~~

В [исследовании 048](research/048-duality.md) система нашла связь между
двумя смешанными гравитационно-электромагнитными модами на разных
заряженных фонах. Для пары $G_2$ и $E_3$ она восстановила масштаб частоты
$11/175$ из [двух уравнений без меток полей](examples/duality/blind.toml).
[Рассеяние](reports/duality/comparison.svg) проверено отдельным расчётом.
В заданной модели [шесть соответствий фиксируют коэффициенты](PhysicsCAS/Duality.lean).
[Руководство](docs/duality.md) показывает, как задать свои полиномы.

## Как найти общую закономерность при неизвестных вкладах источников

~~~sh
uv run --locked python -m physics_cas index examples/index/trial.toml --json build/trial.json
uv run --locked python -m physics_cas index --resume build/trial.json --read examples/index/open.toml --json build/revealed.json
scripts/index --replay
~~~

В [исследовании 047](research/047-index.md) на данных SPARC система нашла
[общую функцию для двух галактик](reports/index/comparison.svg).
Для выбранной модели три радиуса [требуют разных коэффициентов](examples/index/gap.lean)
при дополнительном члене источника. [Явный пример](examples/index/upper.lean)
проходит все 23 точки. При удалении одной внутренней точки допустимы равные
коэффициенты. [Руководство](docs/index.md) показывает, как учесть одну
калибровку на всю серию наблюдений.

## Как найти уравнение и проверить его на новых данных

~~~sh
uv run --locked python -m physics_cas implicit examples/implicit/galaxies.toml --json build/before.json
uv run --locked python -m physics_cas implicit --resume build/before.json --read examples/implicit/odd.toml --json build/after.json
scripts/implicit --replay
~~~

В [исследовании 046](research/046-implicit.md) на средних SPARC три строки
[исключают уравнение](reports/implicit/comparison.svg), проходящее каждую
контрольную пробу отдельно. Для трёхчленов с ньютоновским и корневым
пределами получена [граница совместимости](examples/implicit/threshold.lean)
при произвольной степени. В другом опыте тот же поиск проверяет
[общую связь полей](reports/implicit/fields.json) на четырёх синтетических фонах.
В [руководстве](docs/implicit.md) есть короткий пример с двумя корнями.

## Как проверить закон связи на другом гравитационном фоне

~~~sh
uv run --locked python -m physics_cas tube examples/tube/plan.toml --json build/plan.json
uv run --locked python -m physics_cas tube --resume build/plan.json --read examples/tube/mixed.toml --json build/opened.json
scripts/tube --replay
~~~

В [опыте 045](research/045-tube.md) две разные модели дают одинаковую
метрику. По двум синтетическим измерениям система строит прогноз
на другом фоне и выбирает место для проверки. [Третий исход](reports/tube/comparison.svg)
исключает обе чистые модели. Нашлась совместимая смесь полей.
[Общий вывод](examples/tube/reduction.lean) охватывает произвольный
гладкий профиль в выбранной геометрии. [Руководство](docs/tube.md)
показывает, как передать результат в проверку полных полевых уравнений.

## Как найти общую связь по измерениям разных полей

~~~sh
uv run --locked python -m physics_cas optics examples/optics/blind.toml --json build/law.json
uv run --locked python -m physics_cas workflow examples/workflow/optics.toml --json build/experiment.json
scripts/optics --replay
~~~

В [опыте 044](research/044-optics.md) программа искала, как меняются
шесть электрических и магнитных коэффициентов. Из 7 448 направлений
осталось одно. Для синтетических данных [доказана граница](PhysicsCAS/Optics.lean)
единственности по целым показателям и найден [конкурент](examples/optics/rival.lean)
сразу за этой границей. [Две задержки](reports/optics/comparison.svg)
различают три механизма. Отдельный расчёт на [измерении PVLAS](reports/optics/pvlas.json)
согласуется с нулевым расщеплением скоростей. В [руководстве](docs/optics.md)
есть короткий опыт с раскрытием контрольных показаний.

## Как восстановить модель среды по отражённым волнам

~~~sh
uv run --locked python -m physics_cas scatter examples/scatter/plan.toml --json build/plan.json
uv run --locked python -m physics_cas scatter --resume build/plan.json --read examples/scatter/read.toml --json build/opened.json
scripts/scatter --replay
~~~

В [исследовании 043](research/043-scatter.md) из трёх отношений потоков
и известных внешних сред получено восемь профилей. Одно дополнительное
измерение разделяет все 28 пар. Для двух точных спектров [в Lean](PhysicsCAS/Scatter.lean)
доказана теорема о восстановлении вещественных коэффициентов с точностью
до знака. [Пример с 16 слоями](reports/scatter/comparison.svg) показывает,
как погрешность скрывает разницу между средами. [Руководство](docs/scatter.md)
и [сценарий](examples/workflow/scatter.toml) показывают, как передать
полученную модель в `field` для вывода уравнений и законов сохранения.

## Как сравнить модели без информации о фазе

~~~sh
uv run --locked python -m physics_cas power examples/power/plan.toml --json build/plan.json
uv run --locked python -m physics_cas power --resume build/plan.json --read examples/power/read.toml --json build/opened.json
scripts/power --replay
~~~

В [исследовании 042](research/042-power.md) система выбрала три пробы
и нашла [комбинацию показаний](reports/power/comparison.svg), которая
устраняет неизвестный фон. [Lean](examples/power/opened.lean) проверяет
знак суммы при ограниченных ошибках. Это синтетический опыт с двумя
механизмами смешивания волн. В [руководстве](docs/power.md) можно
повторить поиск на двух осцилляторах.

## Какие наблюдения различают теории

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/response.toml --through plan --json build/plan.json
uv run --locked python -m physics_cas workflow examples/workflow/response.toml --resume build/plan.json --json build/comparison.json
scripts/response --replay
~~~

В [исследовании 041](research/041-response.md) программа сопоставила
восстановленные уравнения связанных волн с альтернативными действиями.
По отдельности каждое доступное измерение оставляет обе гипотезы о механизме
связи. [Два показания вместе](reports/response/comparison.svg) их различают.
Данные синтетические. [Руководство](docs/response.md) показывает, как задать
источник, датчик, единицы и неизвестные параметры.

## От измерений до проверяемого закона

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/fields.toml --through invariants --json build/before.json
uv run --locked python -m physics_cas workflow examples/workflow/fields.toml --resume build/before.json --json build/after.json
uv run --locked python -m physics_cas replay build/after.json
scripts/workflow --replay
scripts/waves --replay
~~~

В [опыте 040](research/040-waves.md) система выбрала три дополнительных
измерения, восстановила уравнения пары полей и нашла два интеграла для
одной моды. Отдельный [контроль на более мелкой сетке](reports/waves/comparison.svg)
исключил семейство с ложной поправкой четвёртого порядка. Данные синтетические.

[Сценарий](examples/workflow/fields.toml) останавливается перед чтением контрольных
данных. При продолжении сначала проверяются сохранённые результаты. Есть
[руководство по сценариям](docs/workflow.md) и [пример со своим полем](docs/waves.md).

## Как восстановить семейства уравнений по данным с погрешностями

~~~sh
uv run --locked python -m physics_cas enclose examples/enclose/noisy.toml --json build/families.json
uv run --locked python -m physics_cas enclose --resume build/families.json --read examples/enclose/readings.toml
uv run --locked python -m physics_cas enclose examples/enclose/joint.toml
scripts/enclose --replay
~~~

В [исследовании 039](research/039-enclose.md) поиск по зашумлённым записям
восстановил две области параметров скрытой динамики и выбрал опыт с учётом
неточной калибровки силы. В отдельном тесте на [таблице DESI DR2](https://pure.port.ac.uk/ws/portalfiles/portal/112032813/DESI_DR2_Results_II.pdf#page=15)
добавление поперечных расстояний [изменило выбор формулы](reports/enclose/comparison.svg).
[Руководство](docs/enclose.md) объясняет, как задать свои уравнения
с погрешностями в обеих частях и проверить результат.

## Как отличить скрытое поле от неизвестной формы силы

~~~sh
uv run --locked python -m physics_cas drive examples/drive/training.toml
uv run --locked python -m physics_cas drive examples/drive/plan.toml --json build/plan.json
uv run --locked python -m physics_cas drive --resume build/plan.json --read examples/drive/readings.toml
scripts/drive --replay
~~~

В [исследовании 038](research/038-drive.md) программа восстанавливает две
модели по одним и тем же синтетическим записям. Они могут давать одинаковые
показания на любом шаге. Из 39 вариантов следующего опыта программа
[выбирает направление силы и момент её измерения](reports/drive/comparison.svg).
[Руководство](docs/drive.md) показывает, как автоматически передать
восстановленные модели в новый опыт и проверить их на отложенных данных.

## Что можно узнать по сигналу удалённого источника

~~~sh
uv run --locked python -m physics_cas passive examples/passive/source.toml
uv run --locked python -m physics_cas passive examples/passive/peak.toml
uv run --locked python -m physics_cas passive examples/passive/dense.toml
scripts/passive --replay
~~~

В [исследовании 037](research/037-passive.md) система строит альтернативу
прямой связи двух полей. Третье поле может воспроизвести обе записи на любом
шаге при согласованном запуске. В отдельном опыте на [открытых данных
GW150914](https://gwosc.org/events/GW150914/) программа проверяет, насколько
точно одна затухающая мода описывает [расчётную волну и записи двух
детекторов](reports/passive/comparison.svg). [Lean](examples/passive/peak.lean)
проверяет нижнюю границу ошибки прямо по отсчётам. [Руководство](docs/passive.md)
включает пример с прогнозом по шести значениям.

## Как выбрать между несколькими законами

~~~sh
uv run --locked python -m physics_cas synth examples/synth/orbit.toml
uv run --locked python -m physics_cas synth examples/synth/free_fall.toml
scripts/synthesis --replay
~~~

В [орбитальной задаче](docs/synthesis.md#от-новых-показаний-к-закону-сохранения)
два синтетических показания допускают четыре простые модели. Система
выбирает различающую пробу. Её результат исключает все четыре варианта.
После ещё одного измерения восстанавливается закон из трёх слагаемых.
[Lean проверяет](examples/synth/integrals.lean) сохранение энергии и момента
в полученном движении.

В [исследовании свободного падения](research/004-free-fall.md) используется
другая постановка. Берём опубликованные результаты MICROSCOPE и Eöt-Wash
и сравниваем 45 пар материалов для следующего опыта в приближённой
двухпараметрической модели. Данные совместимы с нулевым эффектом.

[Руководство synth](docs/synthesis.md) описывает формулы, границы применимости,
выбор эксперимента и проверку неравенств в Lean.

## Лаборатория моделей

~~~sh
uv run --locked python -m physics_cas lab examples/lab/restore_rotation.toml
uv run --locked python -m physics_cas lab examples/lab/point_lift.toml --json build/point.json
scripts/lab --replay
# После scripts/setup
uv run --locked python -m physics_cas lab --replay build/point.json --verify
~~~

В [первом опыте](examples/lab/restore_rotation.toml) требование сохранить
момент позволяет восстановить равенство жёсткостей и нулевое трение.
В [геометрическом опыте](research/003-geometry.md) символьный расчёт
определяет три коэффициента метрики из условия вакуума и выводит движение
пробной частицы. Для [магнитного поля](reports/lab/magnetic_obstruction.json)
та же конструкция нарушает условие вакуума.

[Руководство lab](docs/lab.md) описывает формат, коды выхода и повторение
экспериментов. Lean проверяет сохранение найденных интегралов при полученных
уравнениях. Поиск параметров и геометрические расчёты выполняет SymPy.
В lab используются нормированные величины без проверки единиц.

## Как найти связь между параметрами силы

~~~sh
uv run --locked python -m physics_cas lab examples/action/monopole.toml
uv run --locked python -m physics_cas lab examples/action/magnetic.toml
scripts/action --replay
# После scripts/setup
uv run --locked python -m physics_cas lab examples/action/monopole.toml --branch 1 --verify
~~~

В [опыте с монополем](research/005-monopole.md) программа ищет значение параметра,
при котором появляются новые интегралы. Из двух кандидатов проверку проходит
$h=g^2$. В заданном базисе число интегралов вырастает с четырёх до семи,
а функциональный ранг — с четырёх до пяти. Воспроизведена известная
система MICZ–Кеплера.

В [магнитной модели](examples/action/magnetic.toml) заданы только уравнения
и степень полинома. Программа восстанавливает лагранжиан, выводит энергию
и три заряда. [Руководство](docs/action.md) показывает также обратный путь
от лагранжиана к уравнениям и запуск поиска для модели, восстановленной из измерений.

## Скобки Пуассона и скрытые симметрии

~~~sh
uv run --locked python -m physics_cas examples/kepler.toml --poisson
# После scripts/setup
uv run --locked python -m physics_cas examples/kepler.toml --poisson \
  --verify --emit build/KeplerPoisson.lean --json build/kepler-poisson.json
scripts/symmetries --verify
~~~

Флаг --poisson включает вывод механических импульсов. Из найденного базиса
программа восстанавливает энергию, вычисляет скобки и ищет линейные или
квадратичные связи. В [опыте с Кеплером](research/001-poisson.md) тип алгебры
зависит от знака энергии. В [отчёте](reports/kepler-poisson.json) поле
identities_status относится к проверенным формулам, classification_status
к символьной классификации. Сопротивление движению выходит за рамки
используемой гамильтоновой модели.

## Обратная задача для магнитного поля

Задайте квадратичные части двух предполагаемых интегралов. Следующий
пример ищет магнитное поле, совместимое с уравнениями второй степени
по импульсам. Для углового момента L и механических импульсов P, Q
получается линейная оболочка константы и обратного квадрата радиуса.

~~~sh
uv run --locked python - <<'PY'
from physics_cas.magnetic import L, P, Q, QuadraticSymbol, compatible_fields, x, y
symbols = [QuadraticSymbol.from_polynomial(k) for k in (L*Q, L**2 + L*P)]
print(compatible_fields(symbols, [1, x, y, 1/(x**2+y**2), 1/y**3]))
PY
uv run --locked python -m research.magnetic
diff -u reports/magnetic.json build/magnetic.json
~~~

Эти условия необходимы. Уравнения низших степеней дополнительно ограничивают
поле. В [исследовании 002](research/002-magnetic-ru.md) предложено доказательство
[гипотезы о постоянном поле](https://arxiv.org/pdf/2604.20465#page=20).
Есть [короткая версия](research/002b-local-rigidity-ru.md) и [PDF](output/pdf/planar-magnetic-rigidity.pdf).
Полный вывод ещё требует независимой проверки.

## Исследование семейства сил

~~~sh
uv run --locked python -m physics_cas examples/orbit_family.toml \
  --vary b --json build/orbit.json
scripts/research
~~~

В [орбитальной модели](examples/orbit_family.toml) параметр b меняет
радиальную силу. При общих значениях коэффициентов находятся два интеграла.
При $b=0$ ядро вырастает с двух до четырёх измерений, а число функционально
независимых интегралов возрастает с двух до трёх. Поиск не получает списка
пробных значений b или формул ожидаемых законов.

* Включите inverse_radius = true в TOML для плоской задачи с $r>0$.
  В компонентах силы становится доступна переменная $\rho=1/r$ с именем
  rho. Например, force = ["-g*x*rho^3", "-g*y*rho^3"] задаёт [задачу
  Кеплера](examples/kepler.toml). Моном rho учитывается в общей степени.
  В отчёте --momenta величины $p_i=mv_i$ всегда обозначают механические
  импульсы, в том числе в магнитном поле.
* Укажите --vary и имя одного коэффициента. Для каждого особого значения
  программа подставляет условие в исходные уравнения и повторяет поиск.
  Остальные параметры считаются независимыми. Совпадения нескольких
  параметров можно задать в новой модели одинаковыми именами.
* --json сохраняет уравнения, ненулевой минор общего случая и его индексы,
  проверенные ветви, отвергнутые значения и оставшиеся условия. Нумерация
  интегралов начинается с 1, строк и столбцов матрицы с 0.
  --emit build/Proof.lean записывает общий случай в указанный файл,
  а особые случаи в Proof_case1.lean и далее, если для них найдены интегралы.
* scripts/research сохраняет быстрые прогоны в build/research.
  После scripts/setup команда scripts/research --verify пересобирает
  [проверенные отчёты](reports) для пяти экспериментов.

## Плоское движение и момент импульса

В [central.toml](examples/central.toml) заданы две компоненты нелинейной
силы $\mathbf F=-(k+\lambda r^2)(x,y)$, где $r^2=x^2+y^2$.
Форма, размерность и название искомой величины в модель не входят.

~~~toml
force = [
    "-k*x - lam*x^3 - lam*x*y^2",
    "-k*y - lam*x^2*y - lam*y^3",
]
degree = 2
~~~

У четырёх переменных $x,y,v_x,v_y$ есть 4 линейных и 10 квадратичных
мономов. При произвольных параметрах ядро матрицы их производных одномерно.
Его базис состоит из $h=xv_y-yv_x$, момента импульса на единицу массы.
В режиме --momenta те же 14 мономов строятся по $x,y,p_x,p_y$ при
$p_i=mv_i$. Поиск даёт компоненту момента импульса относительно начала
координат, перпендикулярную плоскости движения

$$
L_z=xp_y-yp_x=m(xv_y-yv_x),\qquad [L_z]=M L^2 T^{-1}.
$$

В [доказательстве для импульсов](examples/CentralMomenta.lean) и
[доказательстве для скоростей](examples/Central.lean) коэффициенты
$k(t),\lambda(t)$ могут меняться со временем. В частности, для любой
траектории с $\mathbf F=a(t)(x,y)$ можно взять $k(t)=-a(t)$ и $\lambda(t)=0$.
Проверка охватывает и этот случай.

~~~sh
uv run --locked python -m physics_cas examples/central.toml --degree 4
uv run --locked python -m physics_cas examples/radial_drag.toml --momenta
uv run --locked python -m physics_cas examples/anisotropic.toml --momenta
~~~

* При степени до четырёх и постоянных $k,\lambda$ из 69 мономов получаются
  $h$, $h^2$ и $2m(v_x^2+v_y^2)+2kr^2+\lambda r^4=4E$.
  Квадрат $h$ не даёт нового функционально независимого закона.
* При [радиальном сопротивлении](examples/radial_drag.toml)
  $\mathbf F=-b(\mathbf r\cdot\mathbf v)\mathbf r$ поиск снова находит $L_z$.
  При этом $\dot E_\mathrm{кин}=-b(\mathbf r\cdot\mathbf v)^2$.
* В [контрольной модели](examples/anisotropic.toml) к $F_y$ добавлено
  $-\delta y$. Для общих значений параметров при степени до двух
  получается NOT_FOUND (код 2). Подстановка прежнего результата даёт
  $\dot L_z=xF_y-yF_x=-\delta xy$. При $\delta=0$ восстанавливается
  исходная сила.

### Что сохраняется после добавления пружины

~~~sh
uv run --locked python -m physics_cas examples/anisotropic.toml --degree 4 --verify
~~~

При увеличении границы до четвёртой степени поиск находит
[два полинома](examples/Anisotropic4.lean). Если сгруппировать их слагаемые
после поиска, получается

$$
I_1=\frac{\lambda}{m}L_z^2
-\delta\left[2mv_y^2+\left(2(k+\delta)+\lambda r^2\right)y^2\right],
\qquad I_2=2I_1+4\delta E_\delta,
$$

где $E_\delta=\frac m2(v_x^2+v_y^2)+\frac k2 r^2+\frac{\lambda}{4}r^4+\frac{\delta}{2}y^2$.
При $\delta=0$ оба полинома становятся кратны
$L_z^2$. Чтобы получить сам $L_z$, нужно повторить поиск с исходной силой.
Lean проверяет сохранение обоих полиномов, а их связь с $L_z$ и энергией
проверяют [символьные тесты](tests/test_planar.py).

## Движение на прямой

Для осциллятора Даффинга поиск до четвёртой степени даёт

$$
m\ddot x=-kx-\lambda x^3,\qquad
I_1(x,v)=2mv^2+2kx^2+\lambda x^4 .
$$

Обычная механическая энергия равна $I_1/4$. Пересчёт в джоули выполняет
только просмотрщик Даффинга после символьного поиска.

Для [линейного сопротивления без пружины](examples/drag.toml) уже на первой
степени получается величина размерности импульса

$$
m\dot v=-\gamma v,\qquad I_1=mv+\gamma x,\qquad
\dot I_1=m\dot v+\gamma v=0 .
$$

До третьей степени базис состоит из $I_1$, $I_1^2$ и $I_1^3$.
Они линейно независимы как полиномы, но две степени не дают дополнительных
функционально независимых законов. Для [свободной частицы](examples/free.toml)
при поиске до первой степени получается скорость $v$.

## Проверка в Lean

Для воспроизведения формальной проверки на новой машине нужны Git и
[elan](https://lean-lang.org/install/). Установочный скрипт получает только
требуемые модули кэша Mathlib. Первая сборка занимает несколько гигабайт.

~~~sh
scripts/setup
uv run --locked python -m physics_cas examples/central.toml \
  --momenta --verify --emit build/CentralMomenta.lean
uv run --locked python -m physics_cas examples/duffing.toml \
  --verify --emit build/Duffing.lean --portrait build/duffing.html
~~~

Откройте созданный локально файл `build/duffing.html` в браузере. При
$m=1,\ k=-1,\ \lambda=1$ есть два устойчивых равновесия и седло.
Кнопка «Уровень барьера» показывает сепаратрису. При отрицательной энергии
доступны две раздельные области движения, при положительной можно переходить
из одной ямы в другую. Линии на графике — уровни энергии, один уровень
может содержать несколько траекторий.

Готовые теоремы можно проверить отдельно.

~~~sh
scripts/lake build PhysicsCAS
scripts/lake env lean examples/Kepler.lean
scripts/lake env lean examples/Fields.lean
scripts/lake env lean examples/Central.lean
scripts/lake env lean examples/CentralMomenta.lean
scripts/lake env lean examples/Duffing.lean
scripts/lake env lean examples/Drag.lean
~~~

## Своя модель

В этом примере на тело действуют постоянная сила и нелинейная сила упругости.

~~~toml
force = "push - a*x - b*x^5"
degree = 6

[dimensions]
a = [1, 0, -2]
~~~

* Строка force задаёт движение на прямой с переменными x, v.
  Массив из двух строк [Fx, Fy] задаёт движение на плоскости с переменными
  x, y, vx, vy. Каждая компонента может зависеть от всех переменных.
  Масса m положительна и постоянна. Поиск считает коэффициенты постоянными
  и не ограничивает их знаки.
* Каждая компонента — сумма произведений коэффициента и степеней переменных
  состояния с указанными знаками или строка "0".
  Имя коэффициента начинается со строчной латинской буквы и может содержать
  строчные буквы, цифры и подчёркивания. Имена переменных состояния, v и m
  зарезервированы. В режиме --momenta также заняты p на прямой или px, py
  на плоскости. Сила на входе всегда задаётся через координаты и скорости.
  Произведение записывается через звёздочку. Поддерживаются степени через
  ^ или **. Сумма показателей одного члена не превышает 7.
* Степень поиска — целое число 1…8, по умолчанию 4. Опция --degree N
  меняет её на один запуск. Время поиска и проверки быстро растёт с числом
  переменных, параметров и степенью.
* Размерность коэффициента следует из размерности силы, делённой на
  размерность монома. Таблица dimensions опциональна и задаёт дополнительные
  проверки в порядке [масса, длина, время]. Например, lam в примере Даффинга
  имеет размерность [1, -2, -2], в СИ это Н/м³. Один и тот же коэффициент
  должен иметь одинаковую размерность в обеих компонентах.
* Таблица values задаёт только начальные значения для иллюстрации.
  Просмотрщик поддерживает форму силы из examples/duffing.toml, массу
  0,1…5 и коэффициенты от −3 до 3 с шагом 0,1 в СИ. Параметры в теореме
  остаются произвольными. Классификация равновесий по экстремумам потенциала
  и численное построение кривых не входят в доказательство.

## Откуда берётся результат

1. [Парсер](physics_cas/model.py) читает ограниченную грамматику без исполнения
   пользовательского кода. Проверяются размерности всех слагаемых.
2. [Поиск](physics_cas/discover.py) строит все непостоянные мономы
   по возрастанию суммарной степени. В режиме --momenta в каждый пробный
   моном перед дифференцированием подставляется $p_i=mv_i$.
   Для каждого столбца вычисляется производная вдоль движения, умноженная
   на массу, $D(P)=\sum_i(mv_i\,\partial_{q_i}P+F_i\,\partial_{v_i}P)$.
   Программа один раз разбирает каждую компоненту векторного поля и строит
   разреженную матрицу сдвигами показателей степеней. Для обратного радиуса
   она использует $\dot\rho=-\rho^3(xv_x+yv_y)$ и приводит мономы по
   соотношению $x^2\rho^2=1-y^2\rho^2$. В базис не попадают тождества,
   следующие из определения радиуса. Для проверки результата используется
   отдельное символьное дифференцирование с делением полиномов.
   Коэффициенты при одинаковых мономах образуют строки матрицы.
   SymPy вычисляет её ядро в точной арифметике.
3. Поиск охватывает сразу все степени от 1 до указанной границы. Вычисления
   идут над полем рациональных функций массы и параметров. Из коэффициентов
   каждого полинома удаляется общий числовой и параметрический множитель.
   Знак выбирается так, чтобы числовой коэффициент старшего монома был
   положительным. Порядок переменных — обратный порядку состояния, затем
   масса и параметры по алфавиту.
   В моделях без дополнительной связи, если степени первого интеграла заполняют ядро целиком,
   выводится этот более простой базис. Для каждого
   результата проверяется тождество $D(I)=0$ и определяется размерность по
   всем его слагаемым. Размерность заранее не фиксируется.
4. [Генератор](physics_cas/lean.py) переводит исходную силу и все найденные
   интегралы в отдельные выражения [на Lean](PhysicsCAS.lean).
   Размерности индексируют тип Signal через
   [Physlib](https://github.com/leanprover-community/physlib).
   Сумма требует совпадения размерностей. Каждая операция конструирует
   свидетельство производной по правилам Mathlib. Числовые значения и
   производные выражены в одной согласованной системе единиц.
5. Lean проверяет, что на любом открытом связном интервале, где
   $q_i'=v_i$ и $v_i'=F_i/m$, значения каждого интеграла в любые два
   момента совпадают. Коэффициенты силы, отсутствующие во всём найденном
   базисе, генератор разрешает менять со временем. Для них тождество
   проверяется поточечно без дифференцирования самой силы.
   При наличии rho Lean выводит её производную из условия
   $\rho^2(x^2+y^2)=1$ на открытом интервале. Для доказательства равенства
   производной нулю генератор может предложить множитель этой связи.
   Lean проверяет полученное тождество самостоятельно.
   Для степеней повторно используются уже доказанные равенства.
   Существование и единственность решений, корректность парсера и физическая
   адекватность закона не утверждаются. Формулировку можно сверить в файле
   --emit. Код генератора и перевод исходной модели остаются частью доверенной
   вычислительной базы.

Из Python вызов discover(model) возвращает результат с полем .invariants
для всех базисных полиномов и .invariant для первого из них, если он есть.
При discover(model, momenta=True) поле .momentum_basis содержит полиномы
по импульсам, а .invariants содержит их запись через скорости для Lean.
Вызов analyze(model, "b") из [physics_cas.family](physics_cas/family.py)
возвращает общий случай и особые значения параметра. Функция
independent_indices(model, result) выбирает функционально независимые
интегралы по минорам якобиана и возвращает индексы Python с нуля.
Lean проверяет сохранение найденных выражений. Вычисления ранга,
полнота базиса и классификация условий остаются на стороне SymPy.

## Как читать статус

Таблица относится к поиску интегралов движения. Для совместного поиска
метрики и полей см. [статусы curved](docs/curved.md#проверка-и-воспроизведение).

| Статус | Смысл |
|---|---|
| SYMBOLIC | Для каждого элемента базиса символьный остаток равен нулю. |
| VERIFIED | При этом запуске Lean принял теорему для всего выведенного базиса, а отчёт об аксиомах прошёл проверку. |
| NOT_FOUND | Поиск не нашёл интеграл заданного класса. Это не доказательство отсутствия других интегралов. |
| UNRESOLVED | Условие требует отдельного анализа. Классификация семейства неполна. |

При проверке разрешены только propext, Classical.choice и Quot.sound.
Пропуск доказательства, неизвестная аксиома или ошибка сборки не дают VERIFIED.
Коды возврата — 0 при успехе, 1 при ошибке проверки или ввода, 2 при отсутствии
результата или ошибке синтаксиса аргументов командной строки, 3 при наличии
неисследованных факторов. Статус VERIFIED относится к конкретному базису.

## Тесты

~~~sh
uv run --locked python -m unittest discover -s tests -v
uv run --locked python -m unittest tests.lean_checks -v
~~~

Второй набор требует scripts/setup. Он проверяет теоремы на прямой и
на плоскости, включая силы, зависящие от скорости, и сертификаты lab. Отрицательные тесты
подменяют коэффициенты, размерность, один из элементов базиса и пробуют
доказать сохранение момента в модели с дополнительной силой вдоль оси y.
