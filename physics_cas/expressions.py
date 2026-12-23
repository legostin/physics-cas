"""Small exact expression language shared by research models. Never evaluates Python."""

import ast
import keyword
import re

import sympy as sp


def symbols(names):
    if not isinstance(names, list) or not all(
        isinstance(n, str)
        and re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]{0,31}", n)
        and not keyword.iskeyword(n)
        for n in names
    ):
        raise ValueError("Ожидался список имён переменных")
    if len(set(names)) != len(names):
        raise ValueError("Повтор имени переменной")
    return tuple(map(sp.Symbol, names))


class Expressions:
    max_length = 512
    max_nodes = 180
    max_weight = 512

    def __init__(self, names, radius=()):
        self.scope = {str(s): s for s in names}
        if len(names) != len(self.scope):
            raise ValueError("Параметры и координаты должны иметь разные имена")
        self.radius2 = None
        self.nonzero = set()
        if radius:
            if len(radius) < 2 or not set(radius) <= set(names) or "r" in self.scope:
                raise ValueError("Радиус требует минимум две координаты и свободное имя r")
            self.radius2 = sum(s**2 for s in radius)
            self.scope["r"] = sp.sqrt(self.radius2)
            self.nonzero.add(self.radius2)

    def parse(self, source):
        if not isinstance(source, str) or not 0 < len(source) <= self.max_length:
            raise ValueError(f"Ожидалось выражение длиной от 1 до {self.max_length} символов")
        try:
            root = ast.parse(source.strip().replace("^", "**"), mode="eval").body
        except (SyntaxError, RecursionError) as exc:
            raise ValueError(f"Синтаксическая ошибка в {source!r}") from exc
        if sum(1 for _ in ast.walk(root)) > self.max_nodes:
            raise ValueError("Слишком сложное выражение")
        weight = 0

        def read(node, depth=1):
            nonlocal weight
            weight += depth
            if weight > self.max_weight:
                raise ValueError("Слишком высокая степень выражения")
            if (
                isinstance(node, ast.Constant)
                and type(node.value) is int
                and abs(node.value) <= 10**12
            ):
                return sp.Integer(node.value)
            if isinstance(node, ast.Name) and node.id in self.scope:
                return self.scope[node.id]
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
                term = read(node.operand, depth)
                return -term if isinstance(node.op, ast.USub) else term
            if isinstance(node, ast.BinOp):
                if isinstance(node.op, ast.Pow):
                    power = read(node.right, depth)
                    if not power.is_Integer or abs(power) > 12:
                        raise ValueError("Нужна целая степень от -12 до 12")
                    left = read(node.left, depth * max(1, abs(int(power))))
                    if power < 0:
                        self.require_nonzero(left)
                    return left**power
                left, right = read(node.left, depth), read(node.right, depth)
                if isinstance(node.op, ast.Add):
                    return left + right
                if isinstance(node.op, ast.Sub):
                    return left - right
                if isinstance(node.op, ast.Mult):
                    return left * right
                if isinstance(node.op, ast.Div):
                    self.require_nonzero(right)
                    return left / right
            raise ValueError(
                f"Недопустимое выражение {source!r}. Используйте имена, целые числа и + - * / ^"
            )

        return read(root)

    def require_nonzero(self, expr):
        if expr == 0:
            raise ValueError("Деление на ноль")
        if expr.free_symbols:
            self.nonzero.add(expr)

    def vector(self, sources, count=None):
        if not isinstance(sources, list) or (count is not None and len(sources) != count):
            raise ValueError("Несовместимое число компонент")
        return tuple(map(self.parse, sources))
