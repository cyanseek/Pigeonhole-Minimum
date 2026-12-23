"""Rebuild only the proof sources with a prebuilt Mathlib (standard library Python)."""
import argparse
from pathlib import Path
import json, subprocess, tempfile, hashlib, os, re, shutil, sys

root = Path(__file__).resolve().parent
order = ("Peeling","Palette","Independence","Accounting","Cooperative",
         "Repetition","Incidence","Filling","Attainment","Minimum","Degrees","Strict","Budget","Rigidity")
version = "4.33.1"
pin = "0df444a360eaa60ab8c11dca51a86af692955474"
required = ["System.edge_bound","System.cooperative","repeated","integral_bound",
            "full_criterion","tight","minimum","System.equality_iff"]

def digest(b):
    return hashlib.sha256(b).hexdigest()

def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--lean", default="lean", help="Lean executable")
    arg.add_argument("--project", type=Path, help="existing Lake project with precompiled dependencies")
    args = arg.parse_args()
    env = os.environ.copy()
    lean = shutil.which(args.lean) or str(Path(args.lean).resolve())
    rev = subprocess.check_output([lean,"--version"],text=True).strip()
    if "version "+version+"," not in rev:
        raise RuntimeError("expected Lean "+version+" with a matching Mathlib")
    report = dict(compiler=rev,mathlib=pin,sources={},axioms={},clean=True)
    libs = []
    if args.project is not None:
        project = args.project.resolve()
        packages = json.loads((project/"lake-manifest.json").read_text("utf8"))["packages"]
        if [q.get("rev") for q in packages if q["name"] == "mathlib"] != [pin]:
            raise RuntimeError("Mathlib pin does not match")
        for item in packages:
            prefix = project/".lake"/"packages"/item["name"]
            lib = prefix/".lake"/"build"/"lib"/"lean"
            if lib.is_dir():
                libs.append(str(lib))
        if not any((Path(p)/"Mathlib"/"Data"/"Real"/"Basic.olean").is_file() for p in libs):
            raise RuntimeError("compiled Mathlib modules unavailable")
        report["pin_checked_in_manifest"]=True
    else:
        # Run under an already configured 'lake env' if no explicit cache
        # is supplied. Relative environment paths must become absolute.
        libs = [str(Path(d).resolve()) for d in env.get("LEAN_PATH","").split(os.pathsep) if d]
        report["pin_checked_in_manifest"]=False
    with tempfile.TemporaryDirectory(prefix="check-") as tmp:
        folder = Path(tmp).resolve()
        env["LEAN_PATH"] = os.pathsep.join([str(folder)] + libs)
        env["LEAN_NUM_THREADS"] = "1"
        for lib in libs:
            if any((Path(lib)/(m+".olean")).exists() for m in order):
                raise RuntimeError("a dependency could shadow a proof module")
        for name in order:
            src = name + ".lean"
            raw = (root/"Formal"/src).read_bytes()
            if re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide|extern)\b",raw):
                raise RuntimeError("unsupported directive in "+name)
            report["sources"][src] = digest(raw)
            (folder/src).write_bytes(raw)
        for name in order:
            command = [lean,"-j1","-M3000","-o",name+".olean",name+".lean"]
            z = subprocess.run(command,cwd=folder,env=env,text=True,encoding="utf8",
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
            if z.returncode or "warning:" in z.stdout or "sorryAx" in z.stdout:
                raise RuntimeError(name+"\n"+z.stdout[:4400])
            if not (folder/(name+".olean")).exists():
                raise RuntimeError("missing object file "+name)
            for key,items in re.findall(r"'CoverBound\.([\w.]+)' depends on axioms: \[(.*?)\]",z.stdout):
                values = sorted(q.strip() for q in items.split(","))
                if values != ["Classical.choice","Quot.sound","propext"]:
                    raise RuntimeError("unexpected axiom in "+key)
                report["axioms"][key] = values
            print("verified",name,file=sys.stderr,flush=True)
        if sorted(report["axioms"]) != sorted(required):
            raise RuntimeError("declarations not checked")
    print(json.dumps(report, sort_keys=True, indent=2))

if __name__ == "__main__":
    main()
