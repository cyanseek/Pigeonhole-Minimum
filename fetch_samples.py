"""Optional small download of the four unmodified upstream files only."""
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

rev="c68783bf7e1b107cbd6813e08708a6306525acc7"
pin=json.loads(Path("inputs.json").read_bytes())
if pin["revision"]!=rev:
    raise ValueError("revision")
dest=Path(sys.argv[1] if len(sys.argv)>1 else "input")
dest.mkdir(parents=True,exist_ok=True)
for n in (9,10):
    for path in ("models/hole%d.mps.gz"%n,"certificates/hole%d.json.gz"%n):
        file=dest/Path(path).name
        url="https://raw.githubusercontent.com/mixedinteger/MIPcc27/"+rev+"/smallset/"+path
        if file.exists():
            body=file.read_bytes()
        else:
            with urllib.request.urlopen(url,timeout=30) as req:
                body=req.read(2000000)
        if hashlib.sha256(body).hexdigest()!=pin["files"][path]:
            raise ValueError("checksum mismatch for "+path)
        if not file.exists():
            with file.open("xb") as stream:
                stream.write(body)
        print(path,len(body),"verified")
