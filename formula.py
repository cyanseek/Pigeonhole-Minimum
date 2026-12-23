"""Construct optimal deletion certificates for the pairwise pigeonhole encoding.

The positive and negative rows identify cells and incompatible pairs. The
output contains no lookup tables or precomputed solution data.
"""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from math import comb
import json,sys,gzip,hashlib

def require(q,msg):
    if not q:raise ValueError(msg)
def read_mps(f):
    rows={};rhs={};binary=set();columns={};bounds={}
    inside=False
    with gzip.open(f,'rt',encoding='ascii')as h:
        for line in h:
            if line.startswith('*')or not line.strip():continue
            w=line.split()
            if not line.startswith(' '):
                sec=w[0];require(sec in ('NAME','ROWS','COLUMNS','RHS','BOUNDS','ENDATA'),'section')
            elif sec=='ROWS':
                if w[0]=='N':continue
                require(w[0]=='G'and w[1]not in rows,'row')
                rows[w[1]]={}
            elif sec=='COLUMNS':
                if w[1]=="'MARKER'":
                    inside=w[2]=="'INTORG'"
                    continue
                name=w[0]
                if inside:binary.add(name)
                columns[name]=1
                for i in range(1,len(w),2):
                    if w[i]in rows:
                        require(name not in rows[w[i]],'duplicate')
                        rows[w[i]][name]=int(w[i+1])
            elif sec=='RHS':
                for i in range(1,len(w),2):rhs[w[i]]=int(w[i+1])
            elif sec=='BOUNDS':
                require(w[0]=='UP' and w[3]=='1','bound')
                bounds[w[2]]=1
    require(set(rows)==set(rhs) and set(columns)==set(bounds)==binary,'binary model')
    return rows,rhs,columns
def decode(f):
    rows,rhs,columns=read_mps(f)
    need={r:frozenset(a)for r,a in rows.items() if rhs[r]==1 and set(a.values())=={1}}
    n=len(need)-1
    require(n>=2 and all(len(c)==n for c in need.values()),'pigeon sets')
    pigeon={x:i for i,xx in enumerate(need.values()) for x in xx}
    require(len(pigeon)==len(columns)==n*(n+1),'disjoint cells')
    parent={x:x for x in columns}
    def root(x):
        while x!=parent[x]:x=parent[x]
        return x
    conflicts={}
    for r,A in rows.items():
        if r in need:continue
        require(len(A)==2 and set(A.values())=={-1} and rhs[r]==-1,'conflict')
        a,b=A
        require(pigeon[a]!=pigeon[b],'different pigeons')
        parent[root(a)]=root(b)
        conflicts[r]=(a,b)
    ids={}
    cells={(pigeon[x],ids.setdefault(root(x),len(ids))):x for x in columns}
    require(len(ids)==n and len(cells)==len(columns),'holes')
    pair={frozenset([cells[i,j],cells[k,j]])for i,k in combinations(range(n+1),2)for j in range(n)}
    require(len(conflicts)==len(pair)and set(map(frozenset,conflicts.values()))==pair,'pairs')
    return n,list(need),conflicts,cells

def construct(n,names,pairs,cells):
    rev={x:t for t,x in cells.items()}
    P=list(range(n+1));H=list(range(n))
    def point(*,missing=(),blocked=()):
        a=[i for i in P if i not in missing]
        b=[j for j in H if j not in blocked]
        require(len(a)==len(b),'assignment')
        return {cells[i,j]:1 for i,j in zip(a,b)}
    def keep(x):return {'action':'keep','certificate':x}
    rows={r:keep(point(missing=[i]))for i,r in enumerate(names)}
    for r,(u,v)in pairs.items():
        i,j=rev[u];k,t=rev[v]
        require(j==t,'pair row')
        x=point(missing=[i,k],blocked=[j])
        x[u]=x[v]=1;rows[r]=keep(x)
    cols={}
    for (i,j),name in cells.items():
        if i<2 or j==0:
            cols[name]={k:{'action':'relax'}for k in ['integrality','lower_bound','upper_bound']}
        else:
            x=point(missing=[0,1,i],blocked=[0,j])
            x.update({cells[p,h]:0.5 for p in (0,1,i)for h in (0,j)})
            cols[name]={'integrality':keep(x)}
    return dict(rows=rows,columns=cols)
def make(f,out):
    n,*args=decode(f)
    d=construct(n,*args)
    raw=(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n').encode()
    if out.exists():require(out.read_bytes()==raw,'refusing overwrite')
    else:out.write_bytes(raw)
    print(n,len(d['rows']),(n-1)**2,len(d['rows'])+(n-1)**2,len(raw),hashlib.sha256(raw).hexdigest())
if __name__=='__main__':make(*map(Path,sys.argv[1:]))
