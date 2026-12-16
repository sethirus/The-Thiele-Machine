"""Combine two child schedules only when both budget entries are known."""
from functools import lru_cache
from pathlib import Path

from load import C, INF, load

D = load(Path(__file__).parent / 'out4')


def child(h, stock, budget):
    return C(D, h, stock, budget)


@lru_cache(None)
def loop(h, stock, budget):
    """Same capacity on both legs. Leave one place open at the turn."""
    size = (2 << h) - 1
    if stock > size:
        return 2 * size
    name = f"M_{h}_{stock}_{stock}_{stock-1}.txt"
    lines = (Path(__file__).parent / 'outM' / name).read_text().splitlines()
    i = min(budget, len(lines)-1)
    prefix = f"e={i} M="
    if not lines[i].startswith(prefix):
        raise ValueError(name)
    price = lines[i][len(prefix):]
    price = INF if price == '-' else int(price)
    if budget > i and price != 2 * size:
        raise ValueError("Unknown return price beyond the measured budgets")
    return price


def crossed(h, stock, budget):
    if budget < 1:
        raise ValueError("The crossing spends a mark")
    least = INF
    for left in range(budget):
        a = child(h-1, stock, left)
        if a is None:
            raise ValueError("Unmeasured child schedule")
        b = loop(h-1, stock-1, budget-1-left)
        least = min(least, a + b + 2)
    return least
