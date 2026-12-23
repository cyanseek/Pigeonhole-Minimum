# Many minimum subsystems at the same size

Fix an integer n ≥ 2 and p > n labeled pigeons. We use the pairwise encoding in [Filling.lean](Formal/Filling.lean). A demand is a row sum at least 1. Each pair of different pigeons in one column has sum at most 1. A retained binary declaration restricts a single cell to {0,1}. Other cells may take any real value.

**Construction.** Select n+1 pigeons. Keep their demands and all their pairwise conflicts in every column. Drop all constraints on the other pigeons. Pick two of the selected rows as flexible and relax every cell in them. In each of the other n−1 rows, relax just one cell, in a column chosen independently for that row. Keep no explicit bounds.

**Why it works.** Each of the n−1 rows with just one relaxed cell has an entry at least 1. Otherwise all of its binary entries vanish and the single remaining cell cannot meet the demand. Such entries occupy distinct columns, because each pair sums to at most 1. In those occupied columns both flexible rows have entries at most zero. Each therefore needs an entry at least 1 in the last column, a contradiction. This argument allows negative values in the relaxed cells.

The resulting count attains the [formal lower bound](Formal/Minimum.lean). The distinct labeled subsystems in this family number

    binom(p,n+1) × binom(n+1,2) × n^(n−1).

The retained demands identify the support. The rows with no binary declarations identify the flexible pair, and the one missing declaration in each remaining row identifies its choice. This proves injectivity and explains the n ≥ 2 restriction. We do not claim that these are all optima.

## Explicit deletion certificates

* To drop one demand, place the other n selected pigeons one per column.
* To drop one conflict, put its two pigeons in the corresponding column and match the others to the remaining columns.
* To drop a retained binary declaration at (i,j), take column j and row i's relaxed column. Put half a unit in each of these two columns for each of the two flexible rows and row i. Match the remaining n−2 rows to the remaining n−2 columns.

All unmentioned entries are zero. Exactly the deleted requirement fails in each construction.

## Breaking ties with costs

For fixed support, give each binary declaration a nonnegative integer cost. In row i compute the sum of all costs minus the largest one. This is its minimum cost as a nonflexible row. Make the two rows with largest residual costs flexible, breaking ties by input order. Every other row omits one most expensive cell. This minimizes the total retained cost within this family in linear time in the matrix size. The argument neither optimizes over other families nor changes the primary objective.

The [example matrix](weights.json) models four jobs competing for three slots. Each of the first three jobs has one expensive declaration in a different slot. Forcing all nonflexible rows to omit the same slot costs at least 13, even after optimizing the flexible pair. Independent omissions cost 4. Both solutions keep 26 requirements. The weights are illustrative.

Run `python -B family.py weights.json` to construct and replay every deletion point. Use `--output path.json` for a new certificate file. This entry point uses p = n+1 and canonical variable labels. The selector is linear in the input size. The separate exact replay enumerates all 2^n column subsets, so use small examples. For large n, call `family.cheapest(weights)` directly.

The argument on this page extends the common-column construction. The Lean sources establish the minimum and the common-column case. Independent column choices, counting, and cost minimization are justified above and checked on finite examples in [test_family.py](test_family.py).
