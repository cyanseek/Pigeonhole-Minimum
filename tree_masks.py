"""Optimize declaration costs among minimum masks with a fully relaxed row."""
from collections import deque
from itertools import combinations
from math import comb
import json


def count(n):
    """Number of distinct masks on n+1 labeled rows with at least one free row."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer n >= 2")
    return (n + 1) * n**(2*n-2) - comb(n+1, 2) * n**(n-1)


def cheapest(weights):
    """Maximize omitted cost by Kruskal's algorithm, trying each possible root."""
    n = len(weights) - 1
    if n < 2 or any(len(row) != n or any(type(x) is not int or x < 0 for x in row)
                    for row in weights):
        raise ValueError("expected an (n+1) by n nonnegative integer matrix, n >= 2")
    edges = sorted((-w, i, j) for i, row in enumerate(weights) for j, w in enumerate(row))
    best = None
    for root in range(n+1):
        parent = list(range(2*n+1))
        size = [1]*len(parent)

        def find(v):
            while v != parent[v]:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        tree = set()
        kept = 0
        for minus_w, i, j in edges:
            if i == root:
                continue
            a, b = find(i), find(n+1+j)
            if a == b:
                kept -= minus_w
            else:
                if size[a] < size[b]:
                    a, b = b, a
                parent[b] = a
                size[a] += size[b]
                tree.add((i, j))
        if best is None or kept < best[0]:
            best = (kept, root, tree)
    return best


def certificate(n, root, edges):
    """Build deletion witnesses from any spanning tree of the remaining cells."""
    if type(n) is not int or n < 2 or type(root) is not int or not 0 <= root <= n:
        raise ValueError("invalid size or root")
    people, holes = range(n+1), range(n)
    edges = set(edges)
    if len(edges) != 2*n-1:
        raise ValueError("wrong edge count")
    adj = {v: [] for v in range(2*n+1) if v != root}
    for i, j in edges:
        if type(i) is not int or type(j) is not int or i not in people or i == root or j not in holes:
            raise ValueError("invalid edge")
        adj[i].append(n+1+j)
        adj[n+1+j].append(i)

    def parents(i):
        prev = {i: None}
        q = deque([i])
        while q:
            v = q.popleft()
            for u in adj[v]:
                if u not in prev:
                    prev[u] = v
                    q.append(u)
        if len(prev) != 2*n:
            raise ValueError("disconnected")
        return prev

    def cell(i, j):
        return f"x{1+i+(n+1)*j}"

    def match(excluded, occupied):
        rows = (i for i in people if i not in excluded)
        cols = (j for j in holes if j not in occupied)
        return {cell(i, j): 1 for i, j in zip(rows, cols, strict=True)}

    def keep(point):
        return {"action": "keep", "certificate": point}

    rows, cols = {}, {}
    for j in holes:
        for a, b in combinations(people, 2):
            point = match({a, b}, {j})
            point[cell(a, j)] = point[cell(b, j)] = 1
            rows[f"c{len(rows)+1}"] = keep(point)
    for i in people:
        rows[f"c{len(rows)+1}"] = keep(match({i}, set()))
        prev = parents(i) if i != root else {}
        for j in holes:
            name = cell(i, j)
            if i == root or (i, j) in edges:
                cols[name] = {k: {"action": "relax"} for k in
                              ("integrality", "lower_bound", "upper_bound")}
                continue
            # Closing this unique tree path makes a cycle. The root splits
            # over its first and last holes, which are necessarily different.
            path = [n+1+j]
            while path[-1] != i:
                path.append(prev[path[-1]])
            on_cycle = {v for v in path if v <= n}
            occupied = {v-n-1 for v in path if v > n}
            point = match(on_cycle | {root}, occupied)
            for a, b in zip(path, path[1:]):
                point[cell(min(a, b), max(a, b)-n-1)] = 0.5
            point[name] = point[cell(root, j)] = point[cell(root, path[-2]-n-1)] = 0.5
            cols[name] = {"integrality": keep(point)}
    return {"rows": rows, "columns": cols}


if __name__ == "__main__":
    import argparse
    import exact
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", help="JSON matrix, one row per pigeon")
    parser.add_argument("--output", help="new file for the verified certificate")
    args = parser.parse_args()
    with open(args.weights, encoding="utf8") as source:
        matrix = json.load(source)
    cost, root, edges = cheapest(matrix)
    n = len(matrix)-1
    raw = json.dumps(certificate(n, root, edges), sort_keys=True, separators=(",", ":"))
    stats = exact.replay(n, exact.load(raw))
    if args.output:
        with open(args.output, "x", encoding="utf8") as f:
            f.write(raw + "\n")
    print(json.dumps(dict(root=root, cost=cost, masks=count(n), **stats)))
