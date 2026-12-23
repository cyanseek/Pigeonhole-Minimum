"""Exact, standard-library replay. This file imports neither constructor nor solver.

With no argument, audit every witness of the generated certificates and
check infeasibility by all subsets of holes. With an input directory, also
parse the upstream compressed MPS files independently and compare the
integrality masks of the separate upstream example certificates.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys


def ensure(test, title):
    if not test:
        raise ValueError(title)


def pairs(data):
    d = dict(data)
    ensure(len(d) == len(data), "duplicate json field")
    return d


def invalid(token):
    raise ValueError("forbidden token " + token)


def load(raw):
    return json.loads(raw, object_pairs_hook=pairs, parse_float=Fraction,
                      parse_constant=invalid)


def canonical(n):
    # The two upstream models use a conflict block for each hole, followed
    # by one demand row per pigeon. Indices below are zero-based.
    p = n + 1
    variables = {"x%d" % (1 + j*p + i): (i, j)
                 for j in range(n) for i in range(p)}
    rows = [((u,j), (v,j)) for j in range(n) for u,v in combinations(range(p),2)]
    rows.extend(range(p))
    return variables, {"c%d" % (1+i): row for i,row in enumerate(rows)}


def verify_text(n, text):
    variables, rows = canonical(n)
    data = [a.split() for a in text.splitlines() if a.strip()]
    must = [["NAME"],["ROWS"],["N","obj"]]
    must += [["G", k] for k in rows]
    must += [["COLUMNS"],["MARK0000","'MARKER'","'INTORG'"]]
    ensure(data[:len(must)] == must, "unexpected MPS header")
    expected = {}
    rhs = {}
    names = {v:k for k,v in variables.items()}
    for key,b in rows.items():
        demand = type(b) is int
        rhs[key] = 1 if demand else -1
        entries = [(b,j) for j in range(n)] if demand else b
        for pos in entries:
            expected[names[pos],key] = rhs[key]
    idx = len(must)
    while data[idx] != ["MARK0001","'MARKER'","'INTEND'"]:
        line = data[idx]
        ensure(len(line) in (3,5), "column syntax")
        for k in range(1,len(line),2):
            a = (line[0],line[k])
            ensure(a in expected and int(line[k+1]) == expected.pop(a), "coefficient")
        idx += 1
    ensure(not expected and data[idx+1] == ["RHS"], "missing entries")
    idx += 2
    while data[idx] != ["BOUNDS"]:
        line = data[idx]
        ensure(line[0] == "rhs" and len(line) in (3,5), "rhs syntax")
        for k in range(1,len(line),2):
            ensure(line[k] in rhs and int(line[k+1]) == rhs.pop(line[k]), "rhs value")
        idx += 1
    ensure(not rhs, "missing rhs")
    ensure(data[idx+1:] == [["UP","bnd",name,"1"] for name in variables]
           + [["ENDATA"]], "domains")
    return len(rows)


def mask(n, data):
    variables, rows = canonical(n)
    ensure(set(data) == {"rows","columns"}, "keys")
    ensure(set(rows) == set(data["rows"]) and set(variables) == set(data["columns"]),
           "wrong encoding")
    ensure(all(d.get("action") == "keep" for d in data["rows"].values()), "row omitted")
    I, A = set(), [0]*(n+1)
    for key, (i, j) in variables.items():
        d = data["columns"][key]
        if d["integrality"]["action"] == "keep":
            ensure(set(d) == {"integrality"}, "redundant bound")
            I.add((i,j))
        else:
            ensure(d == {k: {"action":"relax"} for k in
                         ("integrality","lower_bound","upper_bound")}, "relaxed datum")
            A[i] |= 1 << j
    for S in range(1 << n):
        ensure(sum((block & S).bit_count() >= 2 for block in A) <= S.bit_count(),
               "feasible mask")
    ensure(len(I) == (n-1)**2, "not at proven optimum")
    return I


def replay(n, data):
    variables, rows = canonical(n)
    I = mask(n, data)
    entries = {**data["rows"], **{x:c["integrality"] for x,c in data["columns"].items()
                                   if variables[x] in I}}
    for key, d in entries.items():
        ensure(set(d) == {"action","certificate"} and d["action"] == "keep", "kept datum")
        w = d["certificate"]
        ensure(type(w) is dict and set(w) <= set(variables), "certificate names")
        val = dict.fromkeys(variables.values(), 0)
        for x,v in w.items():
            ensure(type(v) in (int, Fraction) and 2*v in (0,1,2), "doubled point")
            val[variables[x]] = int(2*v)
        broken = [x for x,pos in variables.items() if pos in I and val[pos] == 1]
        for row,b in rows.items():
            if type(b) is int:
                if sum(val[b,j] for j in range(n)) < 2:
                    broken.append(row)
            elif val[b[0]] + val[b[1]] > 2:
                broken.append(row)
        ensure(broken == [key], "wrong violated set at " + key)
    return dict(n=n, row_count=len(rows), binaries=len(I), explicit_bounds=0,
                subset_tests=1 << n, deletions=len(entries), exact_size=len(rows)+len(I))


def negative(n, data):
    failed = []

    def reject(key, test):
        try:
            test()
        except ValueError:
            failed.append(key)
            return
        raise ArithmeticError("negative control accepted: " + key)

    reject("duplicate", lambda: load('{"rows":1,"rows":2}'))
    reject("not finite", lambda: load('{"cell":NaN}'))
    checks = []
    w = data["rows"]["c1"]["certificate"]
    cell = next(x for x,d in data["columns"].items() if d["integrality"]["action"]=="keep")
    free = next(x for x,d in data["columns"].items() if d["integrality"]["action"]=="relax")
    checks.extend([
        ("omitted row", "rows", "c1", {"action":"relax"}),
        ("missing witness", "rows", "c1", {"action":"keep"}),
        ("empty point", "rows", "c1", {"action":"keep","certificate":{}}),
        ("extraneous cell", "rows", "c1", {"action":"keep","certificate":dict(w,z=1)}),
        ("extra bound","columns",free,{**data["columns"][free],"lower_bound":{"action":"keep"}}),
        ("new relaxation","columns",cell,data["columns"][free]),
        ("wrong witness","columns",cell,{"integrality":data["rows"]["c1"]})
    ])
    for v in [True, -1, 2, Fraction(1,3)]:
        point = {**w, next(iter(w)):v}
        checks.append(("invalid value "+repr(v),"rows","c1",{"action":"keep","certificate":point}))
    for tag, section, key, new in checks:
        other = {**data,section:{**data[section],key:new}}
        reject(tag,lambda: replay(n,other))
    return failed


def audit(root=None):
    runs = []
    pin = load(Path("inputs.json").read_bytes())
    for n in (9,10):
        name = "hole%d" % n
        body = Path(name+".json").read_bytes()
        solution = load(body)
        result = replay(n,solution)
        proof = load(Path("receipt%d.json"%n).read_bytes())
        result["sha256"] = sha256(body).hexdigest()
        ensure(proof["solution_sha256"] == result["sha256"], "receipt checksum")
        log = proof["result"]
        ensure(log["passed"] and log["minimal"] and log["infeasible"], "receipt flags")
        ensure(log["counts"]["total_certified"] == log["counts"]["total_kept"] ==
               result["deletions"], "receipt count")
        result["rejected_controls"] = negative(n,solution)
        if root is not None:
            inputfile = name+".mps.gz"
            certfile = name+".json.gz"
            raw = (root / inputfile).read_bytes()
            cert = (root / certfile).read_bytes()
            ensure(sha256(raw).hexdigest() == pin["files"]["models/"+inputfile]
                   == proof["model_sha256"], "MPS checksum")
            ensure(sha256(cert).hexdigest() == pin["files"]["certificates/"+certfile],
                   "sample checksum")
            source = gzip.decompress(raw).decode("ascii")
            result["upstream_MPS_rows"] = verify_text(n,source)
            bad = source.replace("-1","-2",1)
            try:
                verify_text(n,bad)
            except ValueError:
                result["rejected_controls"].append("MPS coefficient")
            else:
                raise ArithmeticError("corrupt MPS accepted")
            sample = mask(n,load(gzip.decompress(cert)))
            result["sample_mask_size"] = len(sample)
            result["mask_symmetric_difference"] = len(sample ^ mask(n,solution))
        runs.append(result)
    return runs


if __name__ == "__main__":
    print(json.dumps(audit(Path(sys.argv[1]) if len(sys.argv)>1 else None),indent=2))
