"""Choose a minimum-size pigeonhole subsystem with low declaration cost.

The objective is lexicographic within the two-flexible-row family. Weights
are nonnegative integers. The generated certificate uses the canonical
row and column names of exact.py for p = n + 1.
"""
from itertools import combinations
from math import comb
import json


def family_size(n, p):
    if type(n) is not int or type(p) is not int or not 2 <= n < p:
        raise ValueError("require integral 2 <= n < p")
    return comb(p, n + 1) * comb(n + 1, 2) * n ** (n - 1)


def cheapest(weights):
    """Return sorted flexible rows, free column per row, total retained cost."""
    n = len(weights) - 1
    if n < 2 or any(len(row) != n or any(type(x) is not int or x < 0 for x in row)
                    for row in weights):
        raise ValueError("expected an (n+1) by n nonnegative integer matrix, n >= 2")
    free = [max(range(n), key=row.__getitem__) for row in weights]
    costs = [sum(row) - row[j] for row, j in zip(weights, free)]
    a = max(range(n + 1), key=costs.__getitem__)
    b = max((i for i in range(n + 1) if i != a), key=costs.__getitem__)
    return tuple(sorted((a, b))), free, sum(costs) - costs[a] - costs[b]


def certificate(n, flexible, free):
    """Build every deletion point, with zero-based row and hole indices."""
    if type(n) is not int or n < 2:
        raise ValueError("need at least two holes")
    people, holes = range(n + 1), range(n)
    if (len(flexible) != 2 or len(set(flexible)) != 2 or
            any(type(i) is not int or i not in people for i in flexible) or
            len(free) != n + 1 or any(type(j) is not int or j not in holes for j in free)):
        raise ValueError("invalid flexible pair or column vector")

    def cell(i, j):
        return f"x{1 + i + j * (n + 1)}"

    def place(skipped, blocked):
        active = (i for i in people if i not in skipped)
        open_holes = (j for j in holes if j not in blocked)
        return {cell(i, j): 1 for i, j in zip(active, open_holes, strict=True)}

    def keep(point):
        return {"action": "keep", "certificate": point}

    rows, columns = {}, {}
    for j in holes:
        for a, b in combinations(people, 2):
            point = place({a, b}, {j})
            point[cell(a, j)] = point[cell(b, j)] = 1
            rows[f"c{len(rows)+1}"] = keep(point)
    for i in people:
        rows[f"c{len(rows)+1}"] = keep(place({i}, set()))
        for j in holes:
            if i in flexible or j == free[i]:
                columns[cell(i, j)] = {k: {"action": "relax"} for k in
                                       ("integrality", "lower_bound", "upper_bound")}
                continue
            trio, pair = {*flexible, i}, {j, free[i]}
            point = place(trio, pair)
            point.update({cell(r, h): 0.5 for r in trio for h in pair})
            columns[cell(i, j)] = {"integrality": keep(point)}
    return {"rows": rows, "columns": columns}


if __name__ == "__main__":
    import argparse
    import exact
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", help="JSON matrix, one row per pigeon")
    parser.add_argument("--output", help="new file for the verified certificate")
    args = parser.parse_args()
    with open(args.weights, encoding="utf8") as source:
        matrix = json.load(source)
    n = len(matrix) - 1
    pair, free, cost = cheapest(matrix)
    raw = json.dumps(certificate(n, pair, free), sort_keys=True, separators=(",", ":"))
    stats = exact.replay(n, exact.load(raw))
    if args.output:
        with open(args.output, "x", encoding="utf8") as f:
            f.write(raw + "\n")
    print(json.dumps(dict(flexible=pair, free=free, cost=cost,
                          family_size=family_size(n, n + 1), **stats)))
