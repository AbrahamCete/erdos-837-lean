# Erdős #837: non-jumps of 3-graphs in Lean 4

This project proves **all four assertions of the first main theorem** of
[the preprint](https://doi.org/10.5281/zenodo.25370845), the local non-jump
criterion, and the conditional reduction from the algebraic boundary to
`2/9`. It does not decide whether `2/9` is a jump or classify all jumps.
The finite census in the second main theorem is separate from these results.

## Reproduce the checks

From the repository root, with Elan available:

```sh
lake exe cache get
lake --no-build build Mathlib
lake build
lake env lean CheckAxioms.lean
```

Lean and Mathlib are both pinned to **v4.34.1**. The second Lake command
checks that the prebuilt Mathlib library is available without compiling it.
If it fails, restore the cache before continuing. For a fresh project build
remove only the local `.lake/build` directory, retaining `.lake/packages`.

[CheckAxioms.lean](CheckAxioms.lean) prints the dependencies of the headline
theorems and key intermediate results. It also checks **every declaration**
in the imported project modules, including private lemmas, against the
allowlist `[propext, Classical.choice, Quot.sound]`. For example:

```text
'Erdos837.split_edge_nonjump' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For an additional kernel replay, run `lake env leanchecker --fresh Erdos837`.
This replays the library and its imports in a fresh environment using
the checker supplied with Lean. It does not recompile Mathlib.

The build imports only Lean, Mathlib and files in this directory. No
external solver, separate data file, Python script or manuscript verifier
is required. All decimal endpoints denote exact rational numbers in `ℝ`.

## Statements

Use `import Erdos837`. The four non-jump assertions are collected in
[`Erdos837.main_theorem`](Erdos837.lean). All names below are in the
`Erdos837` namespace.
A non-jump at `α` means exactly
`∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true`: the input comparison is
strict and the induced vertex sets must grow without bound.

| Theorem | Conclusion |
| --- | --- |
| [`frankl_rodl_nonjump`](Erdos837/FranklRodl.lean) | If every positive `m` has a witness with Lagrangian above `α` but all its subgraphs of order at most `m` have Lagrangian at most `α`, then `α` is a non-jump. |
| [`split_edge_nonjump`](Erdos837/SplitEdge.lean) | A non-jump strictly between `0.24041767916534952185943923` and `0.24041767916534952185943924`. |
| [`below_two_sevenths`](Erdos837/SplitEdge.lean) | A non-jump below `2/7`. |
| [`boundary_reduction`](Erdos837/Boundary.lean) | A jump at `(189 + 15 * Real.sqrt 5) / 961` implies a jump at `2/9`. |
| [`twin_split_nonjump`](Erdos837/TwinSplit.lean) | A non-jump strictly between `0.24258044662013306103908441` and `0.24258044662013306103908442`. |
| [`infinitely_many_nonjumps`](Erdos837/TwinSplit.lean) | Infinitely many distinct non-jumps in `(0.24258567, 0.24258579)`. |
| [`open_intervals`](Erdos837/OpenIntervals.lean) | Pairwise disjoint nondegenerate open intervals of non-jumps in `(0.24310448, 0.24310449)`, converging from above to a non-jump in the same window. |

The windows **locate** the examples. The last theorem does not claim that
the entire window consists of non-jumps. The normalized witnesses are
`splitLimit`, `twinLimit`, `cappedLimit k` and `intervalLimit`.

## How the proofs fit together

**From finite graphs to density.** [Basic](Erdos837/Basic.lean) defines the
raw score as the sum of edge monomials and the Lagrangian as six times
its maximum on probability weights, with value zero for an empty vertex
type. [Blowup](Erdos837/Blowup.lean) and [Density](Erdos837/Density.lean)
prove the exact aggregation identity, its finite-order correction and the
sampling formula. [Criterion](Erdos837/Criterion.lean) fixes the sampling
order *before* selecting the finite witness; the witness excess need not
be uniform in the order.

[Subgraph](Erdos837/Subgraph.lean) proves invariance under injective
relabelling with extra isolated vertices. Thus `LocalBound` quantifies
over arbitrary subgraphs, not just induced ones. At any bounded order
there are only finitely many labelled graphs, so a sequence of values
approaching from above supplies the required local witnesses. In
particular, `split_local_witnesses` is used directly in the proof of
`splitLimit_nonjump`.

**Two descending constructions.** [Graph](Erdos837/Graph.lean) and
[Substitution](Erdos837/Substitution.lean) realize the polynomials by simple
finite graphs. The [split-edge](Erdos837/Split/) and [twin](Erdos837/Twin/)
chains track a marked mass and its raw score. Optimizing a split gives a
positive-part cubic bonus. Descent is proved for the marked profiles on
a controlled parameter range; a final selector turns this into descent
of actual finite Lagrangians. The code does not assume that the unmarked
maxima of nested graphs decrease.

**Exact certificates.** Rather than replaying the manuscript's subdivision
trees, the proof uses rational polynomial identities, products of
nonnegative factors and weighted squares. The signs follow from the cone
inequalities; clearing denominators and normalizing the resulting polynomial
checks every coefficient. For example, inspect
[one cone](Erdos837/Split/Certificates/Cone1.lean) and the
[minimum-support argument](Erdos837/Split/Peak.lean). Finite support
patterns and small edge lists use kernel reduction. Rational Taylor
centers are data, not hypotheses: each link checks the residuals and
propagates upper and lower bounds. The enclosures use
[23 split-edge links](Erdos837/Split/Precision.lean) and
[18 twin links](Erdos837/Twin/Precision.lean), uniformly over all
remaining depths.

**Balanced paths.** [Pure](Erdos837/Intervals/Pure.lean) proves the
seven-slot maximum formula. [Paths](Erdos837/Intervals/Paths.lean)
constructs finite ordered meshes by induction on the numbers of left
and right turns. Pascal's identity counts the available changes, while a
single change controls the mesh size. [Overlap](Erdos837/Intervals/Overlap.lean)
and [Fill](Erdos837/Intervals/Fill.lean) give arbitrarily fine approximations
from below. Interior points then have finite values arbitrarily close
on their right. This avoids choosing an infinite tree.

**Boundary reduction.** [Pair](Erdos837/Pair.lean) adds two equally sized
classes to a host. [`transfer_gap`](Erdos837/Boundary.lean) extracts a
growing subset of the original host and transfers the full target excess
`β - alphaStar`. The argument works with the sequence quantifiers directly.

## Interface and sources

The four definitions in [Basic](Erdos837/Basic.lean) reproduce the
[Formal Conjectures hypergraph interface](https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjecturesForMathlib/Combinatorics/Hypergraph)
(`Finite.lean` and `Extremal.lean`; [Apache 2.0](LICENSES/Apache-2.0.txt)).
They are included locally so no separate Formal Conjectures checkout is
needed. Avoid importing a second copy of the same declarations.

The [manuscript](https://doi.org/10.5281/zenodo.25370845),
[split-edge notes](https://doi.org/10.5281/zenodo.25370845) and
[original verification code](https://doi.org/10.5281/zenodo.25370845) document
the mathematical constructions. They are not build inputs.
