"""Check file hashes and replay the sample and algorithm tests."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from exact import audit
from formula import make

def need(ok,message):
    if not ok:
        raise RuntimeError(message)

def match(file):
    data = subprocess.check_output([sys.executable, "-B", file+".py"])
    old = json.loads(Path(file+".json").read_bytes())
    need(old==json.loads(data),file+" result mismatch")
    print(file,"matches recorded result")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input",type=Path,help="optional directory containing original four gz files")
    parser.add_argument("--full",action="store_true",help="also run finite censuses")
    args = parser.parse_args()
    for line in Path("SHA256SUMS").read_text("ascii").splitlines():
        digest,name=line.split("  ")
        need(hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest,"changed file "+name)
    runs = audit(args.input)
    old = json.loads(Path("exact_upstream.json").read_bytes())
    if args.input is not None:
        need(old==runs,"upstream checks differ")
        with tempfile.TemporaryDirectory() as tmp:
            for n in (9,10):
                out = Path(tmp)/("test%d.json"%n)
                make(args.input/("hole%d.mps.gz"%n),out)
                need(out.read_bytes()==Path("hole%d.json"%n).read_bytes(),"generation mismatch")
    else:
        need(runs==json.loads(Path("exact_offline.json").read_bytes()),"offline checks differ")
    print("accepted deletion witnesses",sum(q["deletions"] for q in runs))
    print("hole subsets checked",sum(q["subset_tests"] for q in runs))
    print("corruptions rejected",sum(len(q["rejected_controls"]) for q in runs))
    if args.full:
        match("exhaust")
        match("graph_tests")
    print("Lean source verification is a separate step. See README.md.")

if __name__=="__main__":
    main()
