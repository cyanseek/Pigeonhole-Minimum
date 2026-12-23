# Minimum infeasible subsystems of the pairwise pigeonhole formulation

The two sample solutions in [MIPcc27](https://github.com/mixedinteger/MIPcc27/tree/c68783bf7e1b107cbd6813e08708a6306525acc7/smallset) use 479 and 642 requirements. Can a smaller conflict explain either infeasibility? Under the original pairwise encoding, both sizes are optimal. This repository provides the [Lean lower bound and matching construction](Formal/Minimum.lean), independently checkable deletion certificates and a way to [choose among many optimal subsystems](FAMILY.md) when some variables cost more to retain.

| Sample | Demands | Conflicts | Binary declarations | Explicit bounds | Minimum |
|---|---:|---:|---:|---:|---:|
| hole9 | 10 | 405 | 64 | 0 | 479 |
| hole10 | 11 | 550 | 81 | 0 | 642 |

Changing the model can change the answer. A single capacity sum per hole, for example, makes the continuous relaxation infeasible by summation. The count here concerns the original variables and pairwise inequalities only.

## The tree criterion

When at least one row is fully relaxed, deleting that row leaves a bipartite graph of free cells. At the minimum counts the system is infeasible exactly when this graph is a tree. See the [proof, costs and counterexample](TREES.md). Both public sample masks are recovered with zero differences, including the one that the two-flexible-row family misses. All deletion points are generated afresh.

```sh
python -B tree_masks.py weights.json
python -B -m unittest test_tree_masks
```

## Choosing an explanation

Run these commands from the repository root with Python 3.11 or later. Only the standard library is needed.

```sh
python -B family.py weights.json
python -B -m unittest test_family
```

The first command returns a verified 26-item subsystem for four demands and three slots. The tests check every member of the family for two through four slots, compare weighted choices with exhaustive search and reject corrupt certificates. See [the construction and proof](FAMILY.md) for scope and cost.

## Statements

For p > n ≥ 1, consider the pairwise assignment encoding with one demand per pigeon, one conflict per pair in each hole and one binary declaration per cell. A declaration includes both original bounds. A relaxed cell can keep either bound separately. Simultaneous minima are n+1 demands, n²(n+1)/2 conflicts, (n−1)² binary declarations and zero explicit bounds. The result permits surplus pigeons and free real coordinates.

For n finite simple graphs on one vertex set, fewer than n²(n+1)/2 edges in total guarantee a cooperative coloring. At equality and n ≥ 3 the only obstruction is the same complete graph on n+1 vertices in every layer, up to common isolated vertices. The two-color case admits other obstructions.

## Ten-second offline check

Start in the extracted directory. Use Python 3.11 or newer with the standard library.

```
python -B verify.py
python -B cooperate.py
python -B overload.py
```

The first command checks all manifest entries, the two canonical instances, 1,121 sparse deletion points using doubled integers and 1,536 subsets in the overload criterion. It also rejects 26 negative controls. The solver receipts are historical records. The command makes no network requests and does not rerun the optimizer.

The graph constructor returns a coloring below the threshold. At equality use `at_threshold(p, graphs)` for n ≥ 3. Each graph consists of pairs of increasing zero-based vertex labels. The overload constructor returns a feasible point for any mask below the declaration minimum. This is a promise algorithm. The exhaustive predicate is available for small arbitrary masks.

## Full finite tests

```
python -B verify.py --full
```

- `exhaust.py` enumerates all masks for (n,p) equal to (1,2), (2,3), (2,4), (3,4), (3,5) and (4,5). It computes feasible masks by direct placement and upward closure. It separately checks multisets of m blocks of size k on m+k−3 symbols. The ranges are k=3 with m=3…6 and k=4,5,6 with m=3…5. A further 240 larger constructions use seed 0.
- `graph_tests.py` computes a census for n=2,3 and n+1 ≤ p ≤ 6. It uses bit sets for all possible last graphs, inclusion-maximal independent sets in the first and complete vertex-permutation orbits of the middle graph. The multiplicities count ordered colors and labeled vertices. Separately, 800 small algorithm tests use seed 0. The census and randomized tests are finite consistency checks.

## Lean proof

The checked toolchain was Lean 4.33.1 with [Mathlib revision 0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Use a Lake project with this Mathlib revision and its compiled dependencies. Run the following command in this directory. Replace the last path with the root of that project.

```
python -B formal_check.py --lean /path/to/lean --project /path/to/lake-project
```

With an already configured LEAN_PATH you may omit `--project`. That mode trusts the current dependency paths and does not check their manifest pin. The script copies the 14 source modules into a new temporary directory, builds them in order and checks axiom reports. It never runs a package update or downloads a compiler. The dependency cache is reused. The recorded [clean build](formal_v2.json) identifies the source hashes and declarations. The standard axioms reported are propositional extensionality, classical choice and quotient soundness.

Read [Filling.lean](Formal/Filling.lean) for the real-valued feasibility definition. [Minimum.lean](Formal/Minimum.lean) proves the lower bound and joint attainment. Counts in that module are doubled because each conflict edge has two orientations. [Cooperative.lean](Formal/Cooperative.lean) proves the graph inequality and [Rigidity.lean](Formal/Rigidity.lean) the equality criterion. [Peeling.lean](Formal/Peeling.lean) proves the deterministic version of the first-vertex argument. The formal statements concern the abstract systems. The executable parsers and tests form the separate link to the original benchmark files.

## Optional original-data reproduction

The source is [MIPcc27 smallset](https://github.com/mixedinteger/MIPcc27/tree/c68783bf7e1b107cbd6813e08708a6306525acc7/smallset). Its supplied solutions already attain 479 and 642. The contribution here is a matching lower bound and an alternative construction. These examples are separate from the scored public panel.

```
python -B fetch_samples.py input
python -B verify.py --input input --full
```

The first command fetches only the four pinned small files, or validates an existing copy. You can alternatively copy the two model and two certificate gzip files to a flat input directory by hand. The second command checks model coefficients and bounds, compares the masks of the original examples, rejects two additional coefficient corruptions and regenerates the alternative solutions byte for byte. Only the masks of the original example certificates are compared. The exact point audit concerns the two new files.

To rerun numerical verification, use the [upstream checker](https://github.com/mixedinteger/MIPcc27/tree/c68783bf7e1b107cbd6813e08708a6306525acc7) with its documented dependencies. The checkout declares version 1.0.0b4. The source-tree API returned `unknown` for the installed package version. Its revision is pinned in inputs.json. For example, after installing that checkout in a separate environment, use its CLI.

```
mipcc-iis-checker --instance input/hole9.mps.gz --solution hole9.json
mipcc-iis-checker --instance input/hole10.mps.gz --solution hole10.json
```

The archived numerical receipts use HiGHS and a 30-second check limit. The mathematical claims are exact. No official competition score, acceptance or priority is claimed. The mathematical investigation, proofs, software, tests and writing received substantial AI assistance. The original benchmark inputs remain with their authors. The certificates here are generated independently. No formal competition submission or peer review is implied.
