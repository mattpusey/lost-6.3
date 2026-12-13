/-
Combinatorics of the `J₁` ("Union Jack") triangulation of `ℝ^κ`, i.e. the barycentric
subdivision of the cubical grid `(2ℤ)^κ` with cubes of side 2.  A top-dimensional cell is
given by an even base point `2 • base`, an ordering of the coordinates and a sign for each
coordinate; its vertices are `v₀ = 2 • base`, `v_{k+1} = v_k + sign (order k) • e_{order k}`.
The triangulation is invariant under all signed coordinate permutations.
-/
import Mathlib

namespace PuseyRudolph.JOne

/-- A top-dimensional cell of the `J₁` triangulation of `ℝ^κ`. -/
structure Cell (κ : Type*) [Fintype κ] where
  /-- half of the even base vertex -/
  base : κ → ℤ
  /-- the order in which the coordinates are stepped -/
  order : Fin (Fintype.card κ) ≃ κ
  /-- the direction of the step in each coordinate -/
  sign : κ → ℤˣ

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

namespace Cell

/-- The `k`-th vertex (`k = 0, …, card κ`) of a cell: coordinate `i` has been stepped iff its
position `order.symm i` is `< k`. -/
def vertex (c : Cell κ) (k : Fin (Fintype.card κ + 1)) : κ → ℤ :=
  fun i => 2 * c.base i + if ((c.order.symm i : ℕ) < (k : ℕ)) then ((c.sign i : ℤˣ) : ℤ) else 0

/-- The vertex set of a cell. -/
def verts (c : Cell κ) : Finset (κ → ℤ) := Finset.univ.image c.vertex

/-- The facet opposite to the `k`-th vertex. -/
def facet (c : Cell κ) (k : Fin (Fintype.card κ + 1)) : Finset (κ → ℤ) :=
  c.verts.erase (c.vertex k)

/-- All vertices of the cell lie in the box `∏ i, [2 lo i, 2 hi i]`. -/
def InBox (c : Cell κ) (lo hi : κ → ℤ) : Prop :=
  ∀ x ∈ c.verts, ∀ i, 2 * lo i ≤ x i ∧ x i ≤ 2 * hi i

/-- The geometric cell: convex hull of the vertices in `ℝ^κ`. -/
def hull (c : Cell κ) : Set (κ → ℝ) :=
  convexHull ℝ ((fun (x : κ → ℤ) (i : κ) => (x i : ℝ)) '' (c.verts : Set (κ → ℤ)))

/-- (J1) The vertices of a cell are distinct. -/
theorem vertex_injective (c : Cell κ) : Function.Injective c.vertex := by
  sorry

theorem card_verts (c : Cell κ) : c.verts.card = Fintype.card κ + 1 := by
  sorry

theorem card_facet (c : Cell κ) (k : Fin (Fintype.card κ + 1)) :
    (c.facet k).card = Fintype.card κ := by
  sorry

/-- (J2) A cell is determined by its vertex set. -/
theorem verts_injective : Function.Injective (verts : Cell κ → Finset (κ → ℤ)) := by
  sorry

/-- (J3) Facet pairing: every facet of a cell lies in exactly one other cell. -/
theorem exists_unique_neighbor [Nonempty κ] (c : Cell κ) (k : Fin (Fintype.card κ + 1)) :
    ∃ c' : Cell κ, c' ≠ c ∧ c.facet k ⊆ c'.verts ∧
      ∀ c'' : Cell κ, c.facet k ⊆ c''.verts → c'' = c ∨ c'' = c' := by
  sorry

/-- (J3') Any set of `card κ` lattice points lies in at most two cells. -/
theorem at_most_two_cells [Nonempty κ] (τ : Finset (κ → ℤ)) (hτ : τ.card = Fintype.card κ)
    (c₁ c₂ c₃ : Cell κ) (h₁ : τ ⊆ c₁.verts) (h₂ : τ ⊆ c₂.verts) (h₃ : τ ⊆ c₃.verts) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  sorry

/-- A `card κ`-subset of the vertex set of a cell is one of its facets. -/
theorem exists_facet_eq (c : Cell κ) (τ : Finset (κ → ℤ)) (hτ : τ.card = Fintype.card κ)
    (h : τ ⊆ c.verts) : ∃ k, τ = c.facet k := by
  sorry

/-- (J4) If the neighbour across a facet leaves the box, the facet lies in a bounding
hyperplane of the box. -/
theorem facet_subset_boundary_of_neighbor_not_inBox [Nonempty κ] (c c' : Cell κ)
    (k : Fin (Fintype.card κ + 1)) (lo hi : κ → ℤ) (hc : c.InBox lo hi) (hne : c' ≠ c)
    (hsub : c.facet k ⊆ c'.verts) (hc' : ¬ c'.InBox lo hi) :
    ∃ i, (∀ x ∈ c.facet k, x i = 2 * lo i) ∨ (∀ x ∈ c.facet k, x i = 2 * hi i) := by
  sorry

/-- (J5) If a facet lies in an even coordinate hyperplane `x i = 2 a`, the two cells containing
it lie strictly on opposite sides: one has a vertex with `x i = 2a + 1`, the other one with
`x i = 2a - 1`. -/
theorem opposite_sides_of_facet_subset_hyperplane [Nonempty κ] (c c' : Cell κ)
    (k : Fin (Fintype.card κ + 1)) (i : κ) (a : ℤ) (hfac : ∀ x ∈ c.facet k, x i = 2 * a)
    (hne : c' ≠ c) (hsub : c.facet k ⊆ c'.verts) :
    ∃ x ∈ c.verts, ∃ x' ∈ c'.verts, (x i - 2 * a) * (x' i - 2 * a) < 0 := by
  sorry

/-- No cell crosses an even coordinate hyperplane. -/
theorem same_side (c : Cell κ) (i : κ) (a : ℤ) :
    (∀ x ∈ c.verts, 2 * a ≤ x i) ∨ (∀ x ∈ c.verts, x i ≤ 2 * a) := by
  sorry

/-- (J9) Two vertices of a cell differ by at most one in every coordinate. -/
theorem abs_sub_le_one (c : Cell κ) {x x' : κ → ℤ} (hx : x ∈ c.verts) (hx' : x' ∈ c.verts)
    (i : κ) : |x i - x' i| ≤ 1 := by
  sorry

/-- (J11) Only finitely many cells lie in a given box. -/
theorem finite_inBox (lo hi : κ → ℤ) : {c : Cell κ | c.InBox lo hi}.Finite := by
  sorry

end Cell

/-- A signed coordinate permutation acting on lattice points. -/
def sperm (e : Equiv.Perm κ) (ε : κ → ℤˣ) (x : κ → ℤ) : κ → ℤ :=
  fun i => ((ε i : ℤˣ) : ℤ) * x (e i)

/-- (J8) The triangulation is invariant under signed coordinate permutations. -/
theorem Cell.exists_verts_eq_image_sperm (c : Cell κ) (e : Equiv.Perm κ) (ε : κ → ℤˣ) :
    ∃ c' : Cell κ, c'.verts = c.verts.image (sperm e ε) := by
  sorry

/-- A point of `ℝ^κ` in general position with respect to the hyperplanes
`x i = m`, `x i ± x j = m` (`m ∈ ℤ`) containing all facets of the triangulation. -/
def Generic (u : κ → ℝ) : Prop :=
  (∀ i, ∀ m : ℤ, u i ≠ m) ∧ ∀ i j, i ≠ j → ∀ m : ℤ, u i + u j ≠ m ∧ u i - u j ≠ m

/-- (J7) A generic point lies in the interior of exactly one cell. -/
theorem exists_unique_cell_of_generic (u : κ → ℝ) (hu : Generic u) :
    ∃ c : Cell κ, u ∈ interior c.hull ∧ ∀ c' : Cell κ, u ∈ c'.hull → c' = c := by
  sorry

section Slice

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]

/-- Embed a point of `ℤ^κ₀` at "time" `t` into `ℤ^(Option κ₀)` (`none` is the time
coordinate). -/
def embed (t : ℤ) (x : κ₀ → ℤ) : Option κ₀ → ℤ := fun o => o.elim t x

/-- (J6a) Every cell of the spatial triangulation, placed at even time `2a`, is a facet of a
space-time cell lying in the slab `2a ≤ t ≤ 2a + 1`, whose vertices project to vertices of the
spatial cell. -/
theorem exists_cell_above (c₀ : Cell κ₀) (a : ℤ) :
    ∃ (c : Cell (Option κ₀)) (k : Fin (Fintype.card (Option κ₀) + 1)),
      c.facet k = c₀.verts.image (embed (2 * a)) ∧
      ∀ x ∈ c.verts, (x none = 2 * a ∨ x none = 2 * a + 1) ∧
        ∃ x₀ ∈ c₀.verts, ∀ i, x (some i) = x₀ i := by
  sorry

/-- (J6b) Every facet of a space-time cell lying in an even time slice `t = 2a` is a cell of
the spatial triangulation. -/
theorem exists_cell_of_facet_in_slice (c : Cell (Option κ₀))
    (k : Fin (Fintype.card (Option κ₀) + 1)) (a : ℤ) (h : ∀ x ∈ c.facet k, x none = 2 * a) :
    ∃ c₀ : Cell κ₀, c.facet k = c₀.verts.image (embed (2 * a)) := by
  sorry

end Slice

end PuseyRudolph.JOne
