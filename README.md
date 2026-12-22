# Unbiased decompositions in every dimension

This repository contains

* [`pusey-rudolph-proof.tex`](pusey-rudolph-proof.tex) — a proof of the Pusey–Rudolph
  conjecture that any two density operators admit an *unbiased* pair of pure-state
  decompositions, `|ψ_i^* φ_j|^2 = tr(ρσ)` for all `i, j`, together with a counterexample to
  the stronger "simultaneously minimal" conjecture. **The proof in the tex file is due to
  6.3 Astra.**
* [`pusey-rudolph-proof-discrete.tex`](pusey-rudolph-proof-discrete.tex) — the same paper with
  the proof of the orthogonal-group zero theorem (page 4) replaced by the elementary
  piecewise-linear argument that the Lean formalisation uses (pages 4–7 of that file). The
  replacement pages were written from the Lean proof; the rest is unchanged.
* [`pusey-rudolph-few-states.tex`](pusey-rudolph-few-states.tex) — a companion note on using **as
  few states as possible** (see the next section).
* [`PuseyRudolph/`](PuseyRudolph) — a complete Lean 4 / Mathlib formalisation of the first proof
  and of the main results of the companion note (about 9000 lines, no `sorry`, no extra axioms).

## How many states are needed?

Let `r = rank ρ ≤ s = rank σ`. The companion note proves that the following numbers of terms
suffice. They depend only on the ranks, not on the dimension.

| Ranks | Terms for `ρ` | Terms for `σ` | Optimal? | Lean |
|---|---|---|---|---|
| `r ≤ 2` | `r` | `s` | yes, for every pair of states | yes |
| `r = 3`, `s` even | `3` | `s` | yes, for every pair of states | yes |
| `r = 3`, `s` odd | `3` | `s + 1` | yes for `s = 3` (worst case) | yes |
| `r ≥ 4`, `s = r` | `2r - 2` | `1 + (r choose 2)` | probably not | from the first proof, for full rank |
| `r ≥ 4`, `s > r` | `2r - 2` | `s + (r - 1)^2` | probably not | no |

So two states on `ℂ^3` need at most `3 + 4` terms (instead of `4 + 4`), and the proof for `r ≤ 3`
is elementary: it does not use the orthogonal-group zero theorem.

`d + d` terms are *not* always enough. For every odd `d ≥ 3` there are full-rank states that need
at least `2d + 1`; for `d = 3` an example is `ρ = σ = diag(4,4,1)/9`. In numerical experiments
`d + (d + 1)` terms always sufficed (and `4 + 4` for `d = 4`), but for ranks of four and more
there is no proof of a bound that is linear in the rank.

## Main results (Lean)

All of the following depend only on the standard axioms `propext`, `Classical.choice`,
`Quot.sound`.

| Statement | Lean name | File |
|---|---|---|
| **Theorem.** For density operators `ρ, σ` on `ℂ^d` there are finite pure-state ensembles with `\|ψ_i^* φ_j\|^2 = tr(ρσ)` for all `i, j`; for `d ≥ 2` with at most `1 + (d choose 2)` and `2d - 2` terms | `exists_unbiased_decompositions`, `hasUnbiasedPair` | `Main.lean` |
| **Consequence.** The maximum average trace distance over (possibly mixed) ensembles is `√(1 - tr(ρσ))`, and the optimal equal-prior success probability is `(1 + √(1 - tr(ρσ)))/2` | `isGreatest_avgTraceDist`, `isGreatest_avgOptSuccess` | `Consequence.lean` |
| **Proposition.** The commuting rank-three states `ρ = diag(1,1,1,0)/3`, `σ = diag(1,1,0,1)/3` need seven terms in total, and seven suffice | `seven_le_of_isUnbiasedPair`, `exists_isUnbiasedPair_three_four`, `not_isUnbiasedPair_three_three` | `Counterexample.lean` |
| **Orthogonal-group zero theorem** (Musin's Theorem 1.1 with `k = d`) | `orthogonalZeroProperty` | `Topology/Model.lean` |
| **Few states, rank ≤ 2.** If `rank ρ ≤ 2`, then `rank ρ` and `rank σ` terms suffice | `FewStates.hasUnbiasedPair_of_rank_le_two` | `FewStates/Small.lean` |
| **Few states, rank ≤ 3.** If `rank ρ ≤ 3` and `rank σ ≤ 2k + 2`, then `3` and `2k + 2` terms suffice; in particular `3 + 4` on `ℂ^3` | `FewStates.hasUnbiasedPair_of_rank_le_three`, `FewStates.exists_unbiased_decompositions_three_four` | `FewStates/Small.lean` |
| **Optimality.** For the full-rank state `ρ = σ = diag(4,4,1)/9` at least seven terms are needed | `FewStates.seven_le`, `FewStates.not_forall_three_three` | `FewStates/Optimal.lean` |

`exists_unbiased_decompositions` is stated using Mathlib notions only (`Matrix.PosSemidef`,
`Matrix.trace`, `vecMulVec`, `dotProduct`, `Complex.normSq`), so it can be read without any
project-specific definitions.

## Map from the paper to the Lean files

| Paper | Lean |
|---|---|
| Definitions, statement of the zero theorem | `Defs.lean` |
| Page 1, equations (2)–(3) | `RealOverlap.lean` |
| Page 2, the sign lemma, equation (4) | `SignLemma.lean`, `SignLemma/` |
| Page 3, balanced pairs and rotations | `SecondEnsemble.lean` |
| Page 3, singular states | `Singular.lean` |
| Page 3, operational bound; page 1, consequence | `Operational.lean`, `Operational/TraceDistance.lean`, `Consequence.lean` |
| Page 4, orthogonal-group zero theorem | `Topology/` (see below) |
| Page 5, counterexample | `Counterexample.lean` |
| Assembly | `Main.lean` |
| Companion note, splitting lemma | `FewStates/Splitting.lean`, `FewStates/Families.lean` |
| Companion note, ranks two and three | `FewStates/Small.lean` |
| Companion note, optimality for `d = 3` | `FewStates/Optimal.lean` |

## How page 4 is formalised

The paper proves the orthogonal-group zero theorem with a smooth equivariant homotopy on
`O(d)`, Sard's theorem and the fact that a compact 1-manifold has an even number of boundary
points. Mathlib currently has neither the general Sard theorem nor the classification of
1-manifolds, so the formalisation proves the same statement by an elementary
piecewise-linear version of the same idea, carried out in the ambient space of all `d × d`
matrices:

* `Topology/Model.lean`, `Topology/Model/` — extend `F` from `O(d)` to all matrices (Tietze,
  then averaging over the signed permutation group `W`) and consider the `W`-equivariant
  homotopy from a model map `M ↦ (MᵀM − 1, off(MᵀΛM))` (modified to be exactly affine near its
  zeros, which form a single free `W`-orbit) to `M ↦ (MᵀM − 1, F̂(M))`.
* `Topology/JOne.lean` — the `J₁` ("Union Jack") triangulation of `ℝ^n`, which is invariant
  under all signed coordinate permutations: facet pairing, boundary facets, time slices,
  and the fact that a generic point lies in the interior of exactly one cell.
* `Topology/Parity.lean` — `n + 2` points in general position in `ℝ^n` have an even number
  of facets whose convex hull contains the origin ("door in, door out").
* `Topology/Counting.lean` — the resulting equivariant double count: the number of boundary
  facets containing a zero is divisible by `2|W|`.
* `Topology/Perturb.lean` — generic equivariant perturbations putting the vertex labels in
  general position, and stability of "the origin is in the hull".
* `Topology/Discrete.lean`, `Topology/Discrete/` — the discrete degree argument: on a fine
  `J₁` triangulation of `cube × [0,1]` the only boundary facets containing a zero are the
  `|W|` translates of one facet at time `0`, contradicting divisibility by `2|W|`.

## Remarks

* The formal proof of the sign lemma never uses the symmetry of `B`, and the construction on
  page 1 never uses `tr σ = 1`.
* The success probability in `Consequence.lean` is defined as an optimum over two-outcome
  measurements `{E, 1 − E}` (the Helstrom setting); the trace distance is defined
  variationally and proved equal to half the sum of the absolute eigenvalues.

## Building

```
lake exe cache get
lake build
```

(Lean `v4.36.0`, Mathlib `v4.36.0`.)
