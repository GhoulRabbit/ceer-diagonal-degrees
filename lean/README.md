# Finite tree arguments in Section 3

These files prove the bigness statements used in Lemmas 3.1 and 3.2.
Here are the hypotheses needed to interpret them.

* In [Systems.lean](Systems.lean), `Tree L R k P b` says there is a finite
  tree rooted at b with legal nodes L, allowed edges R and leaf property P.
  Each internal node has at least k distinct children. For strings use the
  extension order and the immediate-successor relation. At a fixed width,
  `System.big` abstracts the initial columns. It includes no density or
  pruning axiom. The empty system has one admissible tuple.
* [Columns.lean](Columns.lean) appends a tree at each preceding leaf.
  Its alphabet may depend on the entire preceding tuple. A certificate
  for a string must persist when the earlier tuple is legally extended.
  The root must be legal. The proof pushes density through each last
  tree by intersecting the dense sets for its finitely many siblings.
  Starting with `empty_stable`, iterate `Stable.append_column` to handle
  any finite list of such columns. Apply `Stable.extension` with A the
  predicate of belonging to the displayed leaf set and B an upward
  closed small set. The second tuple in the conclusion extends the
  selected leaf and witnesses smallness there. The first tuple alone
  need not do so.
* [LeafExample.lean](LeafExample.lean) verifies this distinction at
  width two. The first alphabet consists of two bits and the second
  of one bit. A bad pair matches the first bit to the second letter.
  The bad set is small at the empty tuple but big above each leaf of
  the displayed system. The proof also supplies a strict extension.
* [Pruning.lean](Pruning.lean) proves binary splitting using a partition
  of the finite successor set. `Prunable.append_column` lifts the result
  through dependent columns when legality and edges are the same at
  all positive widths. Iteration from `empty_prunable` gives the
  bigness implication. Leaf predicates may overlap. In the code,
  witnesses are propositions. The inclusion map of each pruned tree
  into a specified original tree is not a separate object.
* [Sharp.lean](Sharp.lean) gives the weighted bound in Lemma 3.1.
  A color i with target width w(i)+1 costs w(i) units in the sum.
  Width 1 plus the sum suffices. For m colors and target r+1, the
  example `sharp` proves failure at width mr for all positive m and r
  by taking the single-level tree of pairs in Fin m × Fin r. The
  unequal-width lower example is given in the paper.

The construction of the string certificates from computations appears
in the paper. The infinite degree construction, the measure argument,
the reverse mathematics and the Weihrauch reductions are outside these
checks.

## Reproduce

Use Lean 4.19.0 and a built mathlib v4.19.0 with its dependencies. From a
mathlib project directory run the following command with Python 3.10 or
newer, using the full path to this directory.

```text
lake env python -I -S /path/to/lean/verify.py
```

Alternatively put the matching lean executable on PATH and the compiled
mathlib and package directories on LEAN_PATH. Every run compiles the
five files in a new temporary directory, treats warnings as errors and
checks the axioms of all 35 named theorems. The [record](checked.txt)
lists module digests and the axioms reported by Lean. Astra wrote these
files and ran the checks for version 2.0.
