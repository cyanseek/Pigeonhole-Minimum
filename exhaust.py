"""Independent small checks of the overload criterion and the constructive proof."""
from collections import Counter
from itertools import combinations as choose, combinations_with_replacement as multi
from math import comb
from random import Random
import json
from overload import break_small, repeat_witness, verify_filling, require


def brute_force(n, p):
    # Enumerate all elementary placements. A pigeon uses a single slot or
    # splits into two halves. Reject occupied columns directly. No use of f.
    needed = set()

    def visit(i, whole, halves, relaxed):
        if i == p:
            needed.add(relaxed)
            return
        for a in range(n):
            if not (whole | halves) >> a & 1:
                visit(i+1, whole | 1 << a, halves, relaxed)
        for a, b in choose(range(n), 2):
            pair = 1 << a | 1 << b
            if not whole & pair:
                visit(i+1, whole, halves | pair, relaxed | pair << (i * n))

    visit(0, 0, 0, 0)
    total = 1 << (p*n)
    feasible = bytearray(total)
    for support in needed:
        feasible[support] = 1
    # Boolean zeta transform, upward closure under relaxing more cells.
    for d in range(n*p):
        stride = 1 << d
        for h in range(0, total, stride*2):
            for i in range(h, h + stride):
                if feasible[i]:
                    feasible[i+stride] = 1
    return feasible


def masks(n, p, trace):
    direct = brute_force(n,p)
    limit = n*p - (n-1)**2
    sets = [{j for j in range(n) if x >> j & 1} for x in range(1 << n)]
    check = [(s.bit_count()+p-n, [(x & s).bit_count() >= 2 for x in range(1 << n)])
             for s in range(1 << n) if s.bit_count() >= 2]
    checks = [(a, flags) for a, flags in reversed(check)]
    count, optimal, found = 0, 0, 0
    for code, accept in enumerate(direct):
        a = [(code >> (i*n)) & ((1 << n)-1) for i in range(p)]
        overloaded = any(sum(flags[b] for b in a) >= need for need, flags in checks)
        require(accept == overloaded, "feasibility mismatch")
        if not accept:
            count += 1
            require(code.bit_count() <= limit, "theorem refuted")
            optimal += int(code.bit_count() == limit)
        if code.bit_count() > limit:
            found += 1
            blocks = [sets[x] for x in a]
            _, y = break_small(n, blocks, trace)
            verify_filling(n, blocks, y)
    require(optimal > 0, "bound not sharp")
    return dict(n=n, p=p, labeled_masks=len(direct), infeasible=count,
                optimum=(n-1)**2, optimal_masks=optimal, witnesses=found)


def families(trace):
    counts = []
    for k, end in [(3,6), (4,5), (5,5), (6,5)]:
        for m in range(3, end + 1):
            sets = list(choose(range(m+k-3),k))
            number = 0
            for B in multi(sets, m):
                S = repeat_witness(B,k,trace)
                freq = Counter(x for j in S for x in B[j])
                require(S and sum(v >= 2 for v in freq.values()) >= len(S)+k-2,
                        "too few repeated symbols")
                number += 1
            require(number == comb(len(sets)+m-1, m), "incomplete")
            counts.append(dict(k=k,m=m,multisets=number))
    return counts


def larger(trace):
    rng = Random(0)
    checks = 0
    for n, r in [(4,2),(8,1),(10,50),(80,1),(150,5),(400,13)]:
        p = n+r
        for _ in range(40):
            A = [set() for _ in range(p)]
            for y in rng.sample(range(n*p),n*p-(n-1)**2+1):
                A[y//n].add(y % n)
            _, y = break_small(n,A,trace)
            verify_filling(n,A,y)
            checks += 1
    return checks


if __name__ == "__main__":
    trace = Counter()
    result = dict(masks=[masks(n,p,trace) for n,p in
                  ((1,2),(2,3),(2,4),(3,4),(3,5),(4,5))])
    result["k_sets"] = families(trace)
    result["larger_seed_zero"] = larger(trace)
    result["operations"] = dict(sorted(trace.items()))
    require(all(trace[q] for q in ("dense","leaf","isolated","twin","contract",
                                  "lift","peel","all")), "branch not covered")
    print(json.dumps(result,indent=2))
