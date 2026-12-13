/-
The abstract equivariant "door in, door out" double count.
-/
import PuseyRudolph.Topology.Parity

namespace PuseyRudolph

open scoped Classical in
/-- **Equivariant parity count.**  Let `𝒞` be a finite family of "cells", each a set of
`n + 2` points of `X`, such that every set of `n + 1` points lies in at most two cells
(a pseudo-manifold with boundary).  Let a finite group `G` act on `X` preserving `𝒞`, and let
`y : X → V` be an equivariant labelling by vectors of an `n`-dimensional representation `ρ`,
in general position on every cell (the origin is not in the convex hull of the labels of any
`≤ n` points of a cell).  Call a set `τ` of `n + 1` points a *zero facet* if the origin lies
in the convex hull of its labels.  Suppose `G` acts freely on the points of every cell having
a zero facet (`g • x ∈ c` with `x ∈ c` forces `g = 1`).
Then the number of *boundary* zero facets (zero facets lying in exactly one cell) is divisible
by `2 * |G|`. -/
theorem two_mul_card_dvd_card_boundary_zero_facets
    {X : Type*} [DecidableEq X]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {G : Type*} [Group G] [Fintype G] [MulAction G X]
    (ρ : Representation ℝ G V) (n : ℕ) (hn : Module.finrank ℝ V = n)
    (𝒞 : Finset (Finset X)) (y : X → V)
    (hcard : ∀ c ∈ 𝒞, c.card = n + 2)
    (hinv : ∀ (g : G), ∀ c ∈ 𝒞, c.image (fun x => g • x) ∈ 𝒞)
    (hy : ∀ (g : G) (x : X), y (g • x) = ρ g (y x))
    (hpair : ∀ τ : Finset X, τ.card = n + 1 → (𝒞.filter (fun c => τ ⊆ c)).card ≤ 2)
    (hgen : ∀ c ∈ 𝒞, ∀ S : Finset X, S ⊆ c → S.card ≤ n →
      (0 : V) ∉ convexHull ℝ (y '' (S : Set X)))
    (hfree : ∀ c ∈ 𝒞, (∃ τ : Finset X, τ ⊆ c ∧ τ.card = n + 1 ∧
        (0 : V) ∈ convexHull ℝ (y '' (τ : Set X))) →
      ∀ (g : G), ∀ x ∈ c, g • x ∈ c → g = 1) :
    2 * Fintype.card G ∣
      ((𝒞.biUnion (fun c => c.powersetCard (n + 1))).filter (fun τ =>
        (𝒞.filter (fun c => τ ⊆ c)).card = 1 ∧
          (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)))).card := by
  sorry

end PuseyRudolph
