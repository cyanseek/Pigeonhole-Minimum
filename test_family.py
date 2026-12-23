"""Cross-check the variable-column construction with an independent checker."""
from itertools import combinations, product
import json
import unittest
import family
import exact


def masks(n):
    for pair in combinations(range(n+1), 2):
        others = [r for r in range(n+1) if r not in pair]
        for cols in product(range(n), repeat=n-1):
            free = [0] * (n+1)
            for r, j in zip(others, cols):
                free[r] = j
            yield pair, free


class FamilyTest(unittest.TestCase):
    def test_small(self):
        for n in (2, 3, 4):
            seen = set()
            for pair, free in masks(n):
                d = exact.load(json.dumps(family.certificate(n, pair, free)))
                self.assertEqual(exact.replay(n, d)["deletions"], n+1+n*n*(n+1)//2+(n-1)**2)
                seen.add(frozenset(exact.mask(n, d)))
            self.assertEqual(len(seen), family.family_size(n, n+1))

    def test_cost(self):
        for n in (2, 3, 4, 5):
            for weights in ([[1]*n for _ in range(n+1)],
                            [[(i**2 + 7*j + 5*i*j) % 13 for j in range(n)] for i in range(n+1)]):
                def cost(pair, free):
                    return sum(w for i, row in enumerate(weights) for j, w in enumerate(row)
                               if i not in pair and j != free[i])
                pair, free, best = family.cheapest(weights)
                self.assertEqual(cost(pair, free), best)
                self.assertEqual(min(cost(*m) for m in masks(n)), best)

    def test_alternative(self):
        with open("weights.json", encoding="utf8") as source:
            weights = json.load(source)
        pair, free, cost = family.cheapest(weights)
        self.assertEqual(cost, 4)
        common = min(sum(w for i, row in enumerate(weights) for j, w in enumerate(row)
                         if i not in two and j != ref)
                     for two in combinations(range(4), 2) for ref in range(3))
        self.assertEqual(common, 13)
        d = exact.load(json.dumps(family.certificate(3, pair, free)))
        self.assertEqual(exact.replay(3, d)["exact_size"], 26)
        self.assertEqual(len(exact.negative(3, d)), 13)

    def test_domain(self):
        for data in ([[1, 2]]*2, [[-1, 2]]*3, [[True, 1]]*3, [[1, 2], [1, 2], [3]]):
            with self.assertRaises(ValueError):
                family.cheapest(data)
        with self.assertRaises(ValueError):
            family.certificate(3, (0, 0), [0]*4)
        with self.assertRaises(ValueError):
            family.family_size(4, 4)


if __name__ == "__main__":
    unittest.main()
