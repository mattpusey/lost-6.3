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
* [`PuseyRudolph/`](PuseyRudolph) — a complete Lean 4 / Mathlib formalisation of that proof
  (about 8000 lines, no `sorry`, no extra axioms).

## Main results (Lean)

All of the following depend only on the standard axioms `propext`, `Classical.choice`,
`Quot.sound`.

| Statement | Lean name | File |
|---|---|---|
| **Theorem.** For density operators `ρ, σ` on `ℂ^d` there are finite pure-state ensembles with `\|ψ_i^* φ_j\|^2 = tr(ρσ)` for all `i, j`; for `d ≥ 2` with at most `1 + (d choose 2)` and `2d - 2` terms | `exists_unbiased_decompositions`, `hasUnbiasedPair` | `Main.lean` |
| **Consequence.** The maximum average trace distance over (possibly mixed) ensembles is `√(1 - tr(ρσ))`, and the optimal equal-prior success probability is `(1 + √(1 - tr(ρσ)))/2` | `isGreatest_avgTraceDist`, `isGreatest_avgOptSuccess` | `Consequence.lean` |
| **Proposition.** The commuting rank-three states `ρ = diag(1,1,1,0)/3`, `σ = diag(1,1,0,1)/3` need seven terms in total, and seven suffice | `seven_le_of_isUnbiasedPair`, `exists_isUnbiasedPair_three_four`, `not_isUnbiasedPair_three_three` | `Counterexample.lean` |
| **Orthogonal-group zero theorem** (Musin's Theorem 1.1 with `k = d`) | `orthogonalZeroProperty` | `Topology/Model.lean` |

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
