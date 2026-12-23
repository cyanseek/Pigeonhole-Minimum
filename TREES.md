# A tree criterion for optimal binary declarations

Consider n+1 pigeons and n holes, n ≥ 2. Keep every demand and pairwise conflict, exactly (n−1)² binary declarations and no separate bounds. These are the minimum counts from [Minimum.lean](Formal/Minimum.lean). A **free cell** has no binary declaration and may take any real value. Suppose some row r is entirely free.

**Claim.** Remove row r. Join each remaining row to the columns of its free cells. The subsystem is infeasible if and only if this bipartite graph is a tree.

This provides an efficient secondary optimization over all minimum masks with at least one free row. The row need not be specified in advance. The argument below extends the [two-row construction](FAMILY.md) and is separate from the Lean proof of the minimum.

## Proof

There are n² − (n−1)² = 2n−1 edges on 2n vertices. If there is a cycle through t columns, put 1/2 on its edges. Each of its t rows receives one unit. Split r equally between two of those columns. Match the n−t other rows to the n−t unused columns with ones. All unmentioned cells are zero. Every pairwise sum is at most one, and every fractional cell is free. This is feasible.

Conversely, in any feasible point, call a row large if an entry is at least one. Reserve one such column for each large row. These columns are distinct and entries from all other rows there are nonpositive. Let S be the remaining columns. There are |S|+1 rows that are not large. Each must have at least two positive entries in S, both in free cells. In particular |S| ≥ 2. Even after removing r, at least |S| such rows remain. Choose |S| of them. Together with S they span at least 2|S| edges on 2|S| vertices, impossible in a forest. Thus acyclicity suffices for infeasibility, and at this edge count it is equivalent to being a tree.

## Certificates and costs

Relaxing any one more binary declaration adds an edge to the tree. Use the unique path between its endpoints to close a cycle and apply the first construction. The new half entry violates the deleted declaration. For a dropped demand or conflict use the [direct matching witnesses](FAMILY.md#explicit-deletion-certificates).

For fixed r the omitted weight in r is constant. Maximize the remaining omitted weight by finding a maximum spanning tree, weighting each edge by the cost of retaining its cell. Process edges in descending order, skipping any that close a cycle. The usual exchange argument applies. If a maximum tree containing the choices so far lacks the next edge, insert it and remove a cycle edge crossing between two components of the choices so far. That edge cannot be heavier, since it would then have been accepted earlier or already had connected endpoints. Repeat for each r and take the cheapest result. Sorting costs O(n² log n) once. The n+1 union-find passes take O(n³ α(n)) amortized time. The optional full certificate replay separately tests all 2^n column subsets.

## How many labeled masks?

For fixed r the answer is the spanning tree count of K(n,n), namely n^(2n−2). By the matrix-tree theorem, delete one column vertex in the Laplacian. The remaining n by n diagonal block is nI and the Schur complement is nI−J of order n−1, where J is all ones. Its eigenvalues are 1 once and n with multiplicity n−2.

A mask counted twice has two fully free rows. It cannot have three, since deleting one would leave a four-cycle. The second free row already connects every column, so all remaining rows must be leaves. Subtract the double counts to obtain

    (n+1) n^(2n−2) − binom(n+1,2) n^(n−1).

## Evidence and boundary

Run `python -B -m unittest test_tree_masks` and `python -B tree_masks.py weights.json`. Tests check the characterization against the independent subset condition at n=2,3, recover 6 and 270 distinct masks, and verify a long cycle at n=8.

A minimum mask can lack a fully free row. At n=4 take the five free sets {0,1,2}, {0,1,3}, {0,2,3}, {1}, {2}. For every column subset S, at most |S| rows have at least two free cells in S. For pairs this follows by inspection, and larger sets can only use the first three rows. The large-row argument therefore rules out feasibility. There are nine retained declarations. Giving cost one to the free cells of this example and zero to the rest makes its cost zero. Every mask with a fully free row has positive cost, so the tree optimizer is genuinely restricted.

To reproduce the two public example masks, run `python -B fetch_samples.py input` followed by `python -B compare.py input`. Each reference mask supplies costs only. A cell retained in the reference costs zero, a free cell costs one. At fixed cardinality twice the retained cost is the size of the symmetric difference. The script builds fresh deletion certificates without copying the original points.

| Example | Original generated difference | Two-row optimum | Tree optimum | Verified deletions per construction |
|---|---:|---:|---:|---:|
| hole9 | 14 | 0 | 0 | 479 |
| hole10 | 16 | 2 | 0 | 642 |

These figures measure fidelity to known masks. The two primary minimum sizes remain unchanged.
