"""Constructive cooperative coloring below n^2(n+1)/2 total edges.

The inputs are finite simple graphs on a common vertex set 0..p-1.
Each graph is a set of increasing endpoint pairs. A color is a graph
index, so an edge in graph i only forbids using i on both ends.
No external dependencies. Python 3.10+.
"""
from collections import Counter, defaultdict
from itertools import combinations


def check(ok, why):
    if not ok:
        raise ValueError(why)


def bound(n):
    return n*n*(n+1)//2


def order_for(V, neighbors, others, n):
    """Derandomize first-vertex events using their integer lower bounds."""
    N = n+1
    costs = {}
    wins = Counter()
    settled = Counter()
    touched = defaultdict(list)
    for (u,v), q in others.items():
        for a,b in [(u,v),(v,u)]:
            block = neighbors[a] | {a,b}
            goal = (2*N - len(block))*q
            label = (a,b)
            costs[label] = (q,goal,block)
            wins[a] += q*N*N
            for t in block:
                settled[t] += goal
                touched[t].append(label)
    order = []
    remaining = set(V)
    target = sum(goal for _,goal,_ in costs.values())
    realized = 0
    while costs:
        first = max(remaining, key=lambda t: (wins[t]-settled[t],wins[t],-t))
        check(wins[first] >= settled[first], "negative potential step")
        remaining.remove(first)
        order.append(first)
        for e in touched[first]:
            if e not in costs:
                continue
            q,goal,block = costs.pop(e)
            wins[e[0]] -= q*N*N
            if e[0] == first:
                realized += q*N*N
            for t in block:
                settled[t] -= goal
    check(realized >= target, "potential below target")
    order.extend(sorted(remaining))
    # Only local minima are needed. A maximal greedy extension also works.
    visited = set()
    result = set()
    for a in order:
        if neighbors[a].isdisjoint(visited):
            result.add(a)
        visited.add(a)
    covered = sum(q for (u,v),q in others.items() if u in result or v in result)
    check(covered*N*N >= realized, "double count")
    return result, (target,realized,covered)


def pick(V, graphs, trace, prefer_events, equality=False):
    n = len(graphs)
    all_edges = Counter(e for g in graphs.values() for e in g)
    M = sum(all_edges.values())
    threshold = M - bound(n-1)
    check(M < bound(n) or (equality and M==bound(n)), "outside promise")
    d = Counter(v for g in graphs.values() for e in g for v in e)
    # Early singleton / pair shortcuts. If none applies, the degree bounds
    # of the proof imply a successful deterministic order for some graph.
    def small():
        for i,g in graphs.items():
            cap = threshold - len(g)
            if cap < 0:
                return i,set(),"empty",None
            own = Counter(v for e in g for v in e)
            b = {v:d[v]-own[v] for v in V}
            for v in sorted(V):
                if b[v] > cap:
                    return i,{v},"one",None
            for u,v in combinations(sorted(V),2):
                if (u,v) not in g and b[u]+b[v]-all_edges[u,v] > cap:
                    return i,{u,v},"two",None

    def via_events():
        for i,g in graphs.items():
            adj = {v:set() for v in V}
            for u,v in g:
                adj[u].add(v)
                adj[v].add(u)
            I, score = order_for(V,adj,all_edges-Counter(g),n)
            if score[2] + len(g) > threshold:
                return i,I,"events",score

    for f in ((via_events,small) if prefer_events else (small,via_events)):
        ans = f()
        if ans is not None:
            i,I,method,score = ans
            check(not any(u in I and v in I for u,v in graphs[i]),"not independent")
            next_graphs = {j:{(u,v) for u,v in g if not (u in I or v in I)}
                           for j,g in graphs.items() if j != i}
            after = sum(map(len,next_graphs.values()))
            check(after < bound(n-1), "insufficient coverage")
            trace.append(dict(n=n,edges=M,color=i,rule=method,chosen=sorted(I),
                              remaining_edges=after,scores=score))
            return i,I,next_graphs
    raise ArithmeticError("edge bound violated")


def coloring(p, graph_list, prefer_events=False):
    check(type(p) is int and p >= 0 and graph_list,"dimensions")
    inputs = {}
    for i,g in enumerate(graph_list):
        G = set(g)
        check(len(G)==len(g) and all(0<=u<v<p for u,v in G),"not a simple graph")
        inputs[i] = G
    check(sum(map(len,inputs.values())) < bound(len(inputs)), "outside promise")
    graphs = inputs
    colors = [-1]*p
    V = set(range(p))
    trace = []
    while len(graphs)>1:
        i,I,graphs = pick(V,graphs,trace,prefer_events)
        for a in I:
            colors[a] = i
        V -= I
    i,g = next(iter(graphs.items()))
    check(not g, "residual edge")
    for a in V:
        colors[a] = i
    verify(p,graph_list,colors)
    return colors,trace


def verify(p, graphs, assignment):
    check(len(assignment)==p and all(0<=x<len(graphs) for x in assignment),"coverage")
    for i,g in enumerate(graphs):
        check(all(not (assignment[u]==i==assignment[v]) for u,v in g),"conflict")



def at_threshold(p, graph_list):
    """For n>=3 at B_n, return either a coloring or a common K_{n+1}."""
    n = len(graph_list)
    check(n >= 3 and p >= 0, "at least three colors required")
    V = set(range(p))
    edges = Counter()
    for g in graph_list:
        check(len(set(g)) == len(g) and all(0<=u<v<p for u,v in g), "graph")
        edges.update(list(g))
    check(sum(edges.values())==bound(n),"wrong count for equality")
    support = {v for e in edges for v in e}
    if len(support)==n+1:
        check(all(set(g)==set(combinations(sorted(support),2)) for g in graph_list),
              "incomplete clique")
        return dict(clique=sorted(support))
    graphs = [set(g) for g in graph_list]
    # When exactly one graph contains a pair, two colors can take its
    # endpoints together. A missing color that has at most one edge
    # outside the pair gives a direct solution using a third color.
    for (u,v),q in edges.items():
        if q!=1:
            continue
        missing = [i for i,g in enumerate(graphs) if (u,v) not in g]
        for i in missing:
            rest = [e for e in graphs[i] if u not in e and v not in e]
            if len(rest)>1:
                continue
            j = next(t for t in missing if t!=i)
            assignment = [i]*p
            assignment[u] = assignment[v] = j
            if rest:
                z = rest[0][0]
                assignment[z] = next(t for t in range(n) if t not in (i,j))
            verify(p,graphs,assignment)
            return dict(colors=assignment,rule="split")
    # The strict proof estimates now apply to the first step too.
    trace = []
    i,I,next_graphs = pick(V,dict(enumerate(graphs)),trace,False,equality=True)
    rest = sorted(next_graphs)
    colors,_ = coloring(p,[next_graphs[j] for j in rest])
    assignment = [i if v in I else rest[colors[v]] for v in range(p)]
    verify(p,graphs,assignment)
    return dict(colors=assignment,rule=trace[0]["rule"])

if __name__ == "__main__":
    # A disjoint set of matchings. No empty, singleton or independent-pair
    # step alone suffices. This forces the deterministic coverage argument.
    n,p = 6,36
    graphs = [set((u,u+1) for u in range(0,p,2)) for i in range(n)]
    graphs[-1] = set(sorted(graphs[-1])[3:])
    x,t = coloring(p,graphs)
    print("vertices",p,"edges",sum(map(len,graphs)),"bound",bound(n))
    print(t[0])
    print("colors",x)
