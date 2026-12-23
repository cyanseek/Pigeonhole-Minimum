"""Construct a half-integral filling after too few declarations are retained.

The functions use only set incidences. Holes are 0..n-1 and pigeons are
0..p-1. A[i] lists relaxed holes, not fixed cells. The implementation is
iterative, including expansion of contracted sets. Python 3.10+.
"""
from collections import deque
from itertools import islice
from operator import index


def require(ok, message):
    if not ok:
        raise ValueError(message)


def repeat_witness(blocks, k, trace=None):
    """m k-sets on <= m+k-3 labels -> s sets repeating >= s+k-2 labels.

    Return the *indices* of the chosen sets. Labels must be nonnegative
    integers. Repeated input sets are allowed.
    """
    def event(name):
        if trace is not None:
            trace[name] += 1

    edges = {i: set(b) for i, b in enumerate(blocks)}
    m = len(edges)
    require(m >= 1 and k >= 3 and all(len(b) == k for b in edges.values()),
            "nonempty family of k-sets required")
    occ = {}
    for e, labels in edges.items():
        for x in labels:
            require(isinstance(x, int) and x >= 0, "label")
            occ.setdefault(x, set()).add(e)
    pad = m + k - 3 - len(occ)
    require(pad >= 0, "too many symbols")
    for i in range(pad):
        occ[-i - 1] = set()

    small = deque(x for x in occ if len(occ[x]) <= 2)
    live = deque(edges)
    history = {}

    def drop(e):
        v = edges.pop(e)
        for x in v:
            occ[x].remove(e)
            if len(occ[x]) <= 2:
                small.append(x)
        return v

    while True:
        while small and (small[0] not in occ or len(occ[small[0]]) > 2):
            small.popleft()
        if not small:                    # All labels survive any one deletion.
            event("dense")
            chosen = list(edges)[1:]
            break
        x = small.popleft()
        incident = tuple(occ[x])
        if len(incident) <= 1:
            event("isolated" if not incident else "leaf")
            if not incident:
                while live[0] not in edges:
                    live.popleft()
            drop(incident[0] if incident else live.popleft())
            del occ[x]
            continue

        a, b = incident
        u, v = drop(a), drop(b)
        del occ[x]
        if u == v:
            event("twin")
            chosen = [a, b]
            break
        event("contract")
        new = m + len(history)
        history[new] = (a, b)
        # Only one new label is needed after deleting x from u.
        edges[new] = (u - {x}) | {next(iter(v - u))}
        live.append(new)
        for y in edges[new]:
            occ[y].add(new)

    answer = set()
    while chosen:
        h = chosen.pop()
        if h < m:
            answer.add(h)
        else:
            chosen.extend(history[h])
            event("lift")
    return answer


def find_overload(n, A, trace=None):
    """Give S with f(S) >= |S|+p-n for every mask above the theorem's cap.

    This is a promise algorithm. Returning None does not decide feasibility
    at or below the extremal bound.
    """
    require(n >= 1 and len(A) > n, "p > n >= 1 required")
    k = len(A) - n + 2
    at = [set() for _ in range(n)]
    live = [set(a) for a in A]
    for i, a in enumerate(live):
        for j in a:
            require(isinstance(j, int) and 0 <= j < n, "hole index")
            if len(a) >= 2:
                at[j].add(i)
    low = deque(j for j in range(n) if len(at[j]) < k)
    removed = [False] * n
    while low:
        j = low.popleft()
        if removed[j]:
            continue
        removed[j] = True
        if trace is not None:
            trace["peel"] += 1
        for i in at[j]:
            live[i].remove(j)
            if len(live[i]) == 1:
                h = next(iter(live[i]))
                at[h].remove(i)
                if len(at[h]) == k - 1:
                    low.append(h)
    U = [j for j in range(n) if not removed[j]]
    if not U:
        return None
    blocks = [set(islice(at[j], k)) for j in U]
    if len(set().union(*blocks)) >= len(U) + k - 2:
        if trace is not None:
            trace["all"] += 1
        return set(U)
    return {U[h] for h in repeat_witness(blocks, k, trace)}


def filling(n, A, S):
    """A sparse point in doubled units: 1 means one half, 2 means one."""
    p = len(A)
    require(p > n and S <= set(range(n)), "parameters")
    partial = {}
    remaining = []
    for i, a in enumerate(A):
        common = list(islice((h for h in a if h in S), 2))
        if len(partial) < len(S) + p - n and len(common) == 2:
            partial[i] = common
        else:
            remaining.append(i)
    require(len(partial) == len(S) + p - n, "not enough split pigeons")
    y = {(i, j): 1 for i, holes in partial.items() for j in holes}
    for i, j in zip(remaining, sorted(set(range(n)) - S), strict=True):
        y[i, j] = 2
    return y


def break_small(n, masks, trace=None):
    """Construct an exact feasible point for < (n-1)^2 kept declarations."""
    A = [set(block) for block in masks]
    require(len(A) * n - sum(map(len, A)) < (n - 1)**2, "outside promise")
    S = find_overload(n, A, trace)
    require(S is not None, "internal failure: no violating set found")
    return S, filling(n, A, S)


def verify_filling(n, A, y):
    """Check a sparse, doubled witness in O(p+n+support) time."""
    totals = [0] * len(A)
    slots = [0] * n
    for (i, j), val in y.items():
        require(0 <= i < len(A) and 0 <= j < n, "coordinate")
        require(val == 2 or (val == 1 and j in A[i]), "fractional integer cell")
        require(val + slots[j] <= 2, "collision")
        totals[i] += val
        slots[j] = max(slots[j], val)
    require(min(totals) >= 2, "missing pigeon")


if __name__ == "__main__":
    for n, p in [(9, 10), (10, 11), (100, 121)]:
        A = [set(range(n)) for _ in range(p - n + 1)] + [{0} for _ in range(n - 1)]
        A[-1].add(n - 1)
        S, y = break_small(n, A)
        verify_filling(n, A, y)
        print("n =", n, "p =", p, "retained =", (n-1)**2-1, "S =", sorted(S),
              "half entries =", list(y.values()).count(1))
