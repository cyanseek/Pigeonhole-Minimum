"""Exact small-system census by independent-set covers and bit-parallel lookup.

For n=3 only the middle graph is reduced by vertex permutations. Every
relative labeling of the first and last graph is retained. All reported
totals count labeled graphs with ordered colors. No proof code is called
during the census.
"""
from itertools import combinations, permutations
from collections import Counter
from math import comb
from random import Random
import json


def require(ok,why):
    if not ok:
        raise RuntimeError(why)


def relabeled_orbits(p, E, index):
    actions = []
    for perm in permutations(range(p)):
        actions.append([1<<index[tuple(sorted((perm[a],perm[b])))] for a,b in E])
    used = set()
    for g in range(1<<len(E)):
        if g not in used:
            places = [k for k in range(len(E)) if g>>k&1]
            orb = {sum(q[k] for k in places) for q in actions}
            require(g in orb and not (orb & used),"bad orbit")
            used.update(orb)
            yield g,len(orb)
    require(len(used)==1<<len(E),"incomplete orbit enumeration")


def census(n,p):
    require(n in (2,3) and n<p<=6, "census range")
    E = list(combinations(range(p),2))
    edges,vertices = len(E), (1<<p)-1
    threshold = n*n*(n+1)//2
    index = {e:i for i,e in enumerate(E)}
    L = 1 << edges
    all_choices = (1 << L)-1
    # A bit at position g encodes a labeled candidate graph g.
    contains = []
    for i in range(edges):
        step = 1 << i
        pattern = ((1<<step)-1)<<step
        contains.append(pattern*(all_choices//((1<<(2*step))-1)))
    avoid = []
    inside = []
    for subset in range(1<<p):
        cut = 0
        inside_mask = 0
        for k,(u,v) in enumerate(E):
            if subset>>u&1 and subset>>v&1:
                cut |= contains[k]
                inside_mask |= 1<<k
        avoid.append(all_choices ^ cut)
        inside.append(inside_mask)
    # Last graph lookup grouped only by its size.
    classes = [0]*(edges+1)
    for h in range(L):
        classes[h.bit_count()] |= 1<<h
    upto = []
    for s in classes:
        upto.append((upto[-1] if upto else 0)|s)
    # For the first graph it suffices to consider maximal independent sets.
    first = []
    for g in range(L):
        maximal = []
        for a in range(vertices,-1,-1):
            if g & inside[a]:
                continue
            if all(g & inside[a | (1<<v)] for v in range(p) if not (a>>v&1)):
                maximal.append(vertices ^ a)
        require(bool(maximal),"maximal independent sets")
        first.append((g.bit_count(),tuple(sorted(maximal,key=int.bit_count))))
    no_cover = [0,0]
    counts = Counter()
    reps = 0
    relabel = relabeled_orbits(p,E,index) if n==3 else [(None,1)]
    for g2,weight in relabel:
        reps += 1
        second_size = 0 if g2 is None else g2.bit_count()
        if g2 is None:
            blocked = [all_choices^a for a in avoid]
        else:
            blocked = []
            for rest in range(vertices+1):
                failed = all_choices
                a = rest
                while True:
                    if not (g2 & inside[a]):
                        failed &= ~avoid[rest^a]
                    if not a or not failed:
                        break
                    a = (a-1) & rest
                blocked.append(failed)
        for g1,(g1size,rest_sets) in enumerate(first):
            free = threshold-second_size-g1size
            if free < 0:
                continue
            failed = blocked[rest_sets[0]]
            if not failed:
                continue
            for rest in rest_sets[1:]:
                failed &= blocked[rest]
                if not failed:
                    break
            if not failed:
                continue
            if free>0:
                no_cover[0] += weight * (failed & upto[min(free-1,edges)]).bit_count()
            if free<=edges:
                finals = failed & classes[free]
                no_cover[1] += weight * finals.bit_count()
                while finals:
                    last = (finals&-finals).bit_length()-1
                    finals ^= 1<<last
                    same = g1==last and (n==2 or g2==g1)
                    full = same and any(g1==inside[a] for a in range(vertices+1)
                                        if a.bit_count()==n+1)
                    counts["common_clique" if full else "other"] += weight
    require(no_cover[0]==0, "edge bound fails")
    require(counts["common_clique"]==comb(p,n+1), "incorrect clique total")
    require(n!=3 or no_cover[1]==comb(p,n+1),"unexpected equality case")
    return dict(n=n,p=p,threshold=threshold,representatives_of_middle_graph=reps,
                below=sum(comb(n*edges,j) for j in range(threshold)),
                below_uncolorable=no_cover[0],at=comb(n*edges,threshold),
                at_uncolorable=no_cover[1],of_which=dict(counts))


def implementation():
    from cooperate import coloring,at_threshold,verify,bound
    rng = Random(0)
    traces = Counter()
    samples = 0
    for n in range(2,12):
        for p in (n+1,n+2,n+5,2*n+5,4*n+7):
            edges=list(combinations(range(p),2))
            universe=[(i,e) for i in range(n) for e in edges]
            for t in range(16):
                target=bound(n)-1 if t%2==0 else rng.randrange(bound(n))
                if n>=3 and t>=8:
                    target=bound(n)
                F=[set() for _ in range(n)]
                for i,e in rng.sample(universe,target):
                    F[i].add(e)
                if target==bound(n):
                    ans=at_threshold(p,F)
                    if "clique" in ans:
                        K=set(combinations(ans["clique"],2))
                        require(len(K)==comb(n+1,2) and all(g==K for g in F),"invalid obstruction")
                        traces["equality_clique"]+=1
                    else:
                        verify(p,F,ans["colors"])
                        traces["equality_"+ans["rule"]]+=1
                else:
                    x,trace=coloring(p,F,bool(t%3==0))
                    verify(p,F,x)
                    for item in trace:
                        traces["strict_"+item["rule"]]+=1
                samples += 1
    # Explicit non-clique obstruction with two colors and six edges.
    G=[[(0,1),(0,2),(3,4)],[(0,3),(0,4),(1,2)]]
    for a in range(32):
        require(any((a>>u&1)==(a>>v&1)==j for j,g in enumerate(G) for u,v in g),
                "two-color obstruction incorrect")
    return dict(seed=0,samples=samples,trace=dict(sorted(traces.items())),two_colors_checked=32)


if __name__=="__main__":
    runs=[census(n,p) for n in (2,3) for p in range(n+1,7)]
    print(json.dumps(dict(census=runs,implementation=implementation()),indent=2))
