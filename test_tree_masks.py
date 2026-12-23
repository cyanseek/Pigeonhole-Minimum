"""Exhaustive small checks for the spanning tree characterization."""
from itertools import combinations, product
import json
import unittest
import exact
import tree_masks as tm


def obstructed(n, free):
    # Direct subset condition from the full-row theorem, independent of trees.
    for size in range(2, n+1):
        for subset in combinations(range(n), size):
            if sum(sum((i, j) in free for j in subset) >= 2 for i in range(n+1)) > size:
                return False
    return True


class Trees(unittest.TestCase):
    def test_all_masks(self):
        for n in (2, 3):
            seen = set()
            for seq in combinations(product(range(n+1), range(n)), 3*n-1):
                free = frozenset(seq)
                roots = [i for i in range(n+1) if all((i, j) in free for j in range(n))]
                expected = obstructed(n, free)
                for root in roots:
                    edges = {(i, j) for i, j in free if i != root}
                    if expected:
                        data = tm.certificate(n, root, edges)
                        data = exact.load(json.dumps(data))
                        exact.replay(n, data)
                        self.assertEqual(exact.mask(n, data),
                                         set(product(range(n+1), range(n))) - free)
                        seen.add(free)
                    else:
                        with self.assertRaisesRegex(ValueError, "disconnected"):
                            tm.certificate(n, root, edges)
            self.assertEqual(len(seen), tm.count(n))
            for salt in range(5):
                w = [[(i*j + salt*i - j*j + 2*j + 3) % 11 for j in range(n)] for i in range(n+1)]
                cost, root, tree = tm.cheapest(w)
                solution = {(root,j) for j in range(n)} | tree
                self.assertIn(solution, seen)

                def objective(mask):
                    return sum(v for i,row in enumerate(w) for j,v in enumerate(row)
                               if (i,j) not in mask)

                self.assertEqual(cost, objective(solution))
                self.assertEqual(cost, min(map(objective, seen)))

    def test_outside_family(self):
        # The first three rows each have a different omitted hole.
        blocks = [{0,1,2}, {0,1,3}, {0,2,3}, {1}, {2}]
        mask = {(i, j) for i, row in enumerate(blocks) for j in row}
        self.assertEqual(len(mask), 3*4-1)
        self.assertTrue(obstructed(4, mask))
        w = [[int((i,j) in mask) for j in range(4)] for i in range(5)]
        # A general minimizer has cost zero. The restricted optimum is larger.
        self.assertGreater(tm.cheapest(w)[0], 0)

    def test_bad_input(self):
        for w in ([], [[1],[1]], [[0,1],[-1,0],[2,4]], [[True, 1]]*3):
            with self.assertRaises(ValueError):
                tm.cheapest(w)
        with self.assertRaises(ValueError):
            tm.certificate(2, 0, {(0,0),(2,0),(1,1)})

    def test_long_path(self):
        n = 8
        path = {(i,i) for i in range(n)} | {(i,i+1) for i in range(n-1)}
        data = exact.load(json.dumps(tm.certificate(n, n, path)))
        self.assertEqual(exact.replay(n, data)["deletions"], 346)


if __name__ == "__main__":
    unittest.main()
