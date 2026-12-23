"""Compare independently generated optimal masks to the two pinned example masks."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
import exact
import family
import tree_masks


def compare(inputs):
    pins = json.loads(Path("inputs.json").read_bytes())["files"]
    for n in (9, 10):
        name = f"hole{n}.json"
        raw = (inputs / (name + ".gz")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pins["certificates/" + name + ".gz"]:
            raise ValueError("unexpected sample")
        target = exact.mask(n, exact.load(gzip.decompress(raw)))
        weights = [[int((i, j) not in target) for j in range(n)] for i in range(n+1)]
        pair, free, family_cost = family.cheapest(weights)
        tree_cost, root, edges = tree_masks.cheapest(weights)
        solutions = (exact.load(Path(name).read_bytes()),
                     exact.load(json.dumps(family.certificate(n, pair, free))),
                     exact.load(json.dumps(tree_masks.certificate(n, root, edges))))
        diff = [len(exact.mask(n, sol) ^ target) for sol in solutions]
        if diff[1:] != [2*family_cost, 2*tree_cost] or diff[2] != 0:
            raise ArithmeticError("mask mismatch")
        stats = [exact.replay(n, sol) for sol in solutions]
        if stats[1:] != stats[:1]*2:
            raise ArithmeticError("different counts")
        print(name, "symmetric differences", diff, "deletions per solution", stats[0]["deletions"])


if __name__ == "__main__":
    compare(Path(sys.argv[1]))
