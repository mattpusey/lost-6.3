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

set_option linter.unusedSectionVars false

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

/-! ### Auxiliary lemmas -/

theorem ext' {c c' : Cell κ} (hb : c.base = c'.base) (ho : c.order = c'.order)
    (hs : c.sign = c'.sign) : c = c' := by
  cases c; cases c'; simp_all

theorem units_val_eq_or (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem units_eq_or_eq_neg (u v : ℤˣ) : u = v ∨ u = -v := by
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with h' | h' <;>
    simp [h, h']

theorem units_ne_neg (u : ℤˣ) : u ≠ -u := by
  rcases Int.units_eq_one_or u with h | h <;> subst h <;> decide

theorem vertex_apply (c : Cell κ) (k : Fin (Fintype.card κ + 1)) (i : κ) :
    c.vertex k i = 2 * c.base i +
      if ((c.order.symm i : ℕ) < (k : ℕ)) then ((c.sign i : ℤˣ) : ℤ) else 0 := rfl

theorem odd_vertex_iff (c : Cell κ) (k : Fin (Fintype.card κ + 1)) (i : κ) :
    Odd (c.vertex k i) ↔ (c.order.symm i : ℕ) < k := by
  rw [vertex_apply]
  split_ifs with h
  · simp only [h, iff_true]
    rcases units_val_eq_or (c.sign i) with h' | h' <;> rw [h']
    · exact ⟨c.base i, by ring⟩
    · exact ⟨c.base i - 1, by ring⟩
  · simp [h]

theorem card_filter_symm_lt (o : Fin (Fintype.card κ) ≃ κ) {m : ℕ} (hm : m ≤ Fintype.card κ) :
    (Finset.univ.filter fun i => ((o.symm i : ℕ) < m)).card = m := by
  have : (Finset.univ.filter fun i => ((o.symm i : ℕ) < m)) =
      (Finset.univ.filter fun q : Fin (Fintype.card κ) => (q : ℕ) < m).map o.toEmbedding := by
    ext i; simp [Finset.mem_map_equiv]
  rw [this, Finset.card_map, Fin.card_filter_val_lt]; omega

/-- Number of odd coordinates of a lattice point. -/
def oddCount (x : κ → ℤ) : ℕ := (Finset.univ.filter fun i => Odd (x i)).card

theorem oddCount_vertex (c : Cell κ) (k : Fin (Fintype.card κ + 1)) :
    oddCount (c.vertex k) = k := by
  unfold oddCount
  simp_rw [odd_vertex_iff]
  exact card_filter_symm_lt c.order (by have := k.isLt; omega)

theorem eq_of_vertex_eq {c c' : Cell κ} {j j' : Fin (Fintype.card κ + 1)}
    (h : c.vertex j = c'.vertex j') : j = j' := by
  have := congrArg oddCount h
  rw [oddCount_vertex, oddCount_vertex] at this
  exact Fin.ext this

/-- (J1) The vertices of a cell are distinct. -/
theorem vertex_injective (c : Cell κ) : Function.Injective c.vertex := by
  intro k k' h
  exact eq_of_vertex_eq h

theorem mem_verts {c : Cell κ} {x : κ → ℤ} : x ∈ c.verts ↔ ∃ j, c.vertex j = x := by
  simp [verts]

theorem vertex_mem_verts (c : Cell κ) (j : Fin (Fintype.card κ + 1)) : c.vertex j ∈ c.verts :=
  mem_verts.2 ⟨j, rfl⟩

theorem mem_facet {c : Cell κ} {k : Fin (Fintype.card κ + 1)} {x : κ → ℤ} :
    x ∈ c.facet k ↔ ∃ j, j ≠ k ∧ c.vertex j = x := by
  simp only [facet, Finset.mem_erase, mem_verts]
  constructor
  · rintro ⟨hne, j, rfl⟩
    exact ⟨j, fun h => hne (h ▸ rfl), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨fun h => hj (c.vertex_injective h), j, rfl⟩

theorem vertex_mem_facet (c : Cell κ) {j k : Fin (Fintype.card κ + 1)} (h : j ≠ k) :
    c.vertex j ∈ c.facet k :=
  mem_facet.2 ⟨j, h, rfl⟩

theorem card_verts (c : Cell κ) : c.verts.card = Fintype.card κ + 1 := by
  rw [verts, Finset.card_image_of_injective _ c.vertex_injective]
  simp

theorem card_facet (c : Cell κ) (k : Fin (Fintype.card κ + 1)) :
    (c.facet k).card = Fintype.card κ := by
  rw [facet, Finset.card_erase_of_mem (c.vertex_mem_verts k), card_verts]
  simp

theorem pos_lt_iff_of_vertex_eq {c c' : Cell κ} {j : Fin (Fintype.card κ + 1)}
    (h : c'.vertex j = c.vertex j) (i : κ) :
    (c'.order.symm i : ℕ) < j ↔ (c.order.symm i : ℕ) < j := by
  rw [← odd_vertex_iff, ← odd_vertex_iff, h]

theorem order_eq_of_symm {o o' : Fin (Fintype.card κ) ≃ κ} (h : ∀ i, o'.symm i = o.symm i) :
    o' = o := by
  have : o'.symm = o.symm := Equiv.ext h
  simpa using congrArg Equiv.symm this

theorem eq_order_of_pos {o : Fin (Fintype.card κ) ≃ κ} {i : κ} {m : ℕ}
    (h : (o.symm i : ℕ) = m) (hm : m < Fintype.card κ) : i = o ⟨m, hm⟩ := by
  rw [← o.apply_symm_apply i]
  congr 1
  exact Fin.ext h

theorem nat_eq_of_lt_iff {p q n k : ℕ} (hp : p < n) (hq : q < n)
    (hk : k = 0 ∨ k = n) (h : ∀ j ≤ n, j ≠ k → (p < j ↔ q < j)) : p = q := by
  have h1 := h (p + 1)
  have h2 := h (q + 1)
  omega

theorem nat_cases_of_lt_iff {p q n k : ℕ} (hp : p < n) (hq : q < n)
    (hk0 : 0 < k) (hkn : k < n) (h : ∀ j ≤ n, j ≠ k → (p < j ↔ q < j)) :
    p = q ∨ ((p + 1 = k ∨ p = k) ∧ (q + 1 = k ∨ q = k)) := by
  have h1 := h (p + 1)
  have h2 := h (q + 1)
  have h3 := h p
  have h4 := h q
  have h5 := h (k - 1)
  have h6 := h (k + 1)
  omega

/-- A cell is determined by its vertex function. -/
theorem eq_of_vertex_eq_all {c c' : Cell κ} (h : ∀ j, c'.vertex j = c.vertex j) : c' = c := by
  have hb : c'.base = c.base := by
    funext i
    have := congrFun (h 0) i
    simp [vertex_apply] at this
    exact this
  have hpos : ∀ i, c'.order.symm i = c.order.symm i := by
    intro i
    apply Fin.ext
    refine nat_eq_of_lt_iff (c'.order.symm i).isLt (c.order.symm i).isLt (Or.inl rfl) ?_
    intro j hj _
    exact pos_lt_iff_of_vertex_eq (h ⟨j, by omega⟩) i
  refine ext' hb (order_eq_of_symm hpos) ?_
  funext i
  have := congrFun (h (Fin.last _)) i
  simp only [vertex_apply, Fin.val_last, (c'.order.symm i).isLt, (c.order.symm i).isLt, ite_true,
    hb] at this
  exact Units.ext (by simpa using this)

/-- (J2) A cell is determined by its vertex set. -/
theorem verts_injective : Function.Injective (verts : Cell κ → Finset (κ → ℤ)) := by
  intro c c' h
  symm
  apply eq_of_vertex_eq_all
  intro j
  have : c'.vertex j ∈ c.verts := h ▸ c'.vertex_mem_verts j
  obtain ⟨j', hj'⟩ := mem_verts.1 this
  rw [← hj', eq_of_vertex_eq hj']

/-! ### Neighbours -/

/-- The neighbour across the facet opposite to the even vertex `v₀`. -/
def shiftFirst (c : Cell κ) : Cell κ where
  base i := if (c.order.symm i : ℕ) = 0 then c.base i + c.sign i else c.base i
  order := c.order
  sign i := if (c.order.symm i : ℕ) = 0 then -c.sign i else c.sign i

/-- The neighbour across the facet opposite to the last vertex `v_N`. -/
def flipLast (c : Cell κ) : Cell κ where
  base := c.base
  order := c.order
  sign i := if (c.order.symm i : ℕ) + 1 = Fintype.card κ then -c.sign i else c.sign i

/-- The cell obtained by swapping the steps at positions `p` and `q`. -/
def swapAt (c : Cell κ) (p q : Fin (Fintype.card κ)) : Cell κ where
  base := c.base
  order := (Equiv.swap p q).trans c.order
  sign := c.sign

/-- The neighbour of a cell across the facet opposite to its `k`-th vertex. -/
def nbr (c : Cell κ) (k : Fin (Fintype.card κ + 1)) : Cell κ :=
  if (k : ℕ) = 0 then c.shiftFirst
  else if hN : (k : ℕ) = Fintype.card κ then c.flipLast
  else c.swapAt ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ ⟨k, by have := k.isLt; omega⟩

theorem nbr_of_eq_zero (c : Cell κ) {k : Fin (Fintype.card κ + 1)} (hk : (k : ℕ) = 0) :
    c.nbr k = c.shiftFirst := by
  simp [nbr, hk]

theorem nbr_of_eq_card (c : Cell κ) {k : Fin (Fintype.card κ + 1)} (hk0 : (k : ℕ) ≠ 0)
    (hk : (k : ℕ) = Fintype.card κ) : c.nbr k = c.flipLast := by
  rw [nbr, ite_eq_right hk0, dite_eq_left hk]

theorem nbr_of_lt (c : Cell κ) {k : Fin (Fintype.card κ + 1)} (hk0 : (k : ℕ) ≠ 0)
    (hk : (k : ℕ) < Fintype.card κ) :
    c.nbr k = c.swapAt ⟨(k : ℕ) - 1, by omega⟩ ⟨k, hk⟩ := by
  simp [nbr, hk0, hk.ne]

theorem shiftFirst_vertex (c : Cell κ) {j : Fin (Fintype.card κ + 1)} (hj : (j : ℕ) ≠ 0) :
    c.shiftFirst.vertex j = c.vertex j := by
  funext i
  simp only [vertex_apply, shiftFirst]
  split_ifs <;> (try simp only [Units.val_neg]) <;> omega

theorem shiftFirst_vertex_zero (c : Cell κ) (i : κ) :
    c.shiftFirst.vertex 0 i =
      c.vertex 0 i + if (c.order.symm i : ℕ) = 0 then 2 * (c.sign i : ℤ) else 0 := by
  simp only [vertex_apply, shiftFirst, Fin.val_zero]
  split_ifs <;> (try simp only [Units.val_neg]) <;> omega

theorem flipLast_vertex (c : Cell κ) {j : Fin (Fintype.card κ + 1)}
    (hj : (j : ℕ) ≠ Fintype.card κ) : c.flipLast.vertex j = c.vertex j := by
  funext i
  have := j.isLt
  simp only [vertex_apply, flipLast]
  split_ifs <;> omega

theorem flipLast_vertex_last (c : Cell κ) (i : κ) :
    c.flipLast.vertex (Fin.last _) i = c.vertex (Fin.last _) i -
      if (c.order.symm i : ℕ) + 1 = Fintype.card κ then 2 * (c.sign i : ℤ) else 0 := by
  have := (c.order.symm i).isLt
  simp only [vertex_apply, flipLast, Fin.val_last]
  split_ifs <;> (try simp only [Units.val_neg]) <;> omega

theorem swapAt_order_symm (c : Cell κ) (p q : Fin (Fintype.card κ)) (i : κ) :
    (c.swapAt p q).order.symm i = Equiv.swap p q (c.order.symm i) := by
  show ((Equiv.swap p q).trans c.order).symm i = _
  rw [Equiv.symm_trans_apply, Equiv.symm_swap]

theorem swap_val {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (x : Fin n) :
    ((Equiv.swap (⟨k - 1, by omega⟩ : Fin n) ⟨k, hkn⟩ x : Fin n) : ℕ) =
      if (x : ℕ) = k - 1 then k else if (x : ℕ) = k then k - 1 else x := by
  rcases eq_or_ne x ⟨k - 1, by omega⟩ with rfl | h1
  · simp only [Equiv.swap_apply_left, Fin.val_mk]
    split_ifs <;> omega
  rcases eq_or_ne x ⟨k, hkn⟩ with rfl | h2
  · simp only [Equiv.swap_apply_right, Fin.val_mk]
    split_ifs <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h1' : (x : ℕ) ≠ k - 1 := fun h => h1 (Fin.ext h)
  have h2' : (x : ℕ) ≠ k := fun h => h2 (Fin.ext h)
  rw [ite_eq_right h1', ite_eq_right h2']

theorem swapAt_vertex (c : Cell κ) {k : ℕ} (hk0 : 0 < k) (hkN : k < Fintype.card κ)
    {j : Fin (Fintype.card κ + 1)} (hj : (j : ℕ) ≠ k) :
    (c.swapAt ⟨k - 1, by omega⟩ ⟨k, hkN⟩).vertex j = c.vertex j := by
  funext i
  simp only [vertex_apply, swapAt_order_symm, swap_val hk0 hkN]
  simp only [swapAt]
  split_ifs <;> omega

theorem swapAt_vertex_mid (c : Cell κ) {k : ℕ} (hk0 : 0 < k) (hkN : k < Fintype.card κ) (i : κ) :
    (c.swapAt ⟨k - 1, by omega⟩ ⟨k, hkN⟩).vertex ⟨k, by omega⟩ i =
        c.vertex ⟨k - 1, by omega⟩ i ∨
      (c.swapAt ⟨k - 1, by omega⟩ ⟨k, hkN⟩).vertex ⟨k, by omega⟩ i =
        c.vertex ⟨k + 1, by omega⟩ i := by
  simp only [vertex_apply, swapAt_order_symm, swap_val hk0 hkN]
  simp only [swapAt]
  split_ifs <;> omega

theorem eq_or_eq_shiftFirst {c c' : Cell κ} (hN : 0 < Fintype.card κ)
    (h : ∀ j : Fin (Fintype.card κ + 1), (j : ℕ) ≠ 0 → c'.vertex j = c.vertex j) :
    c' = c ∨ c' = c.shiftFirst := by
  have hpos : ∀ i, c'.order.symm i = c.order.symm i := by
    intro i; apply Fin.ext
    refine nat_eq_of_lt_iff (c'.order.symm i).isLt (c.order.symm i).isLt (Or.inl rfl) ?_
    intro j hj hj0
    exact pos_lt_iff_of_vertex_eq (h ⟨j, by omega⟩ hj0) i
  have hord : c'.order = c.order := order_eq_of_symm hpos
  have hlast : ∀ i, 2 * c'.base i + c'.sign i = 2 * c.base i + c.sign i := by
    intro i
    have := congrFun (h (Fin.last _) (by simp; omega)) i
    simpa [vertex_apply, (c'.order.symm i).isLt, (c.order.symm i).isLt] using this
  have hone : ∀ i, (c.order.symm i : ℕ) ≠ 0 → c'.base i = c.base i := by
    intro i hi
    have := congrFun (h ⟨1, by omega⟩ (by simp)) i
    simp only [vertex_apply, hpos] at this
    split_ifs at this with h1 <;> omega
  obtain ⟨a, ha⟩ : ∃ a, (c.order.symm a : ℕ) = 0 := ⟨c.order ⟨0, hN⟩, by simp⟩
  have hia : ∀ i, (c.order.symm i : ℕ) = 0 → i = a :=
    fun i hi => c.order.symm.injective (Fin.ext (by rw [hi, ha]))
  rcases units_eq_or_eq_neg (c'.sign a) (c.sign a) with hs | hs
  · left
    refine ext' ?_ hord ?_
    · funext i
      by_cases hi : (c.order.symm i : ℕ) = 0
      · rw [hia i hi]; have := hlast a; rw [hs] at this; omega
      · exact hone i hi
    · funext i
      by_cases hi : (c.order.symm i : ℕ) = 0
      · rw [hia i hi]; exact hs
      · apply Units.ext; have := hlast i; have := hone i hi; omega
  · right
    refine ext' ?_ hord ?_
    · funext i
      simp only [shiftFirst]
      split_ifs with hi
      · rw [hia i hi]; have := hlast a; rw [hs, Units.val_neg] at this; omega
      · exact hone i hi
    · funext i
      simp only [shiftFirst]
      split_ifs with hi
      · rw [hia i hi]; exact hs
      · apply Units.ext; have := hlast i; have := hone i hi; omega

theorem eq_or_eq_flipLast {c c' : Cell κ} (hN : 0 < Fintype.card κ)
    (h : ∀ j : Fin (Fintype.card κ + 1), (j : ℕ) ≠ Fintype.card κ → c'.vertex j = c.vertex j) :
    c' = c ∨ c' = c.flipLast := by
  have hpos : ∀ i, c'.order.symm i = c.order.symm i := by
    intro i; apply Fin.ext
    refine nat_eq_of_lt_iff (c'.order.symm i).isLt (c.order.symm i).isLt (Or.inr rfl) ?_
    intro j hj hjN
    exact pos_lt_iff_of_vertex_eq (h ⟨j, by omega⟩ hjN) i
  have hord : c'.order = c.order := order_eq_of_symm hpos
  have hb : c'.base = c.base := by
    funext i
    have := congrFun (h 0 (by simp; omega)) i
    simpa [vertex_apply] using this
  have hprev : ∀ i, (c.order.symm i : ℕ) + 1 ≠ Fintype.card κ → c'.sign i = c.sign i := by
    intro i hi
    have := congrFun (h ⟨Fintype.card κ - 1, by omega⟩ (by simp; omega)) i
    simp only [vertex_apply, hpos, hb] at this
    have hlt : (c.order.symm i : ℕ) < Fintype.card κ - 1 := by
      have := (c.order.symm i).isLt; omega
    simp only [hlt, ite_true] at this
    exact Units.ext (by omega)
  obtain ⟨b, hb'⟩ : ∃ b, (c.order.symm b : ℕ) + 1 = Fintype.card κ :=
    ⟨c.order ⟨Fintype.card κ - 1, by omega⟩, by simp; omega⟩
  have hib : ∀ i, (c.order.symm i : ℕ) + 1 = Fintype.card κ → i = b := by
    intro i hi; apply c.order.symm.injective; apply Fin.ext; omega
  rcases units_eq_or_eq_neg (c'.sign b) (c.sign b) with hs | hs
  · left; refine ext' hb hord ?_
    funext i
    by_cases hi : (c.order.symm i : ℕ) + 1 = Fintype.card κ
    · rw [hib i hi]; exact hs
    · exact hprev i hi
  · right; refine ext' hb hord ?_
    funext i
    simp only [flipLast]
    split_ifs with hi
    · rw [hib i hi]; exact hs
    · exact hprev i hi

theorem eq_or_eq_swapAt {c c' : Cell κ} {k : ℕ} (hk0 : 0 < k) (hkN : k < Fintype.card κ)
    (h : ∀ j : Fin (Fintype.card κ + 1), (j : ℕ) ≠ k → c'.vertex j = c.vertex j) :
    c' = c ∨ c' = c.swapAt ⟨k - 1, by omega⟩ ⟨k, hkN⟩ := by
  have hb : c'.base = c.base := by
    funext i
    have := congrFun (h 0 (by simp; omega)) i
    simpa [vertex_apply] using this
  have hs : c'.sign = c.sign := by
    funext i
    have := congrFun (h (Fin.last _) (by simp; omega)) i
    simp only [vertex_apply, Fin.val_last, (c'.order.symm i).isLt, (c.order.symm i).isLt,
      ite_true, hb] at this
    exact Units.ext (by omega)
  have hcases : ∀ i, (c'.order.symm i : ℕ) = c.order.symm i ∨
      (((c'.order.symm i : ℕ) + 1 = k ∨ (c'.order.symm i : ℕ) = k) ∧
        ((c.order.symm i : ℕ) + 1 = k ∨ (c.order.symm i : ℕ) = k)) := by
    intro i
    refine nat_cases_of_lt_iff (c'.order.symm i).isLt (c.order.symm i).isLt hk0 hkN ?_
    intro j hj hjk
    exact pos_lt_iff_of_vertex_eq (h ⟨j, by omega⟩ hjk) i
  obtain ⟨a, ha⟩ : ∃ a, (c.order.symm a : ℕ) = k - 1 := ⟨c.order ⟨k - 1, by omega⟩, by simp⟩
  obtain ⟨b, hb2⟩ : ∃ b, (c.order.symm b : ℕ) = k := ⟨c.order ⟨k, hkN⟩, by simp⟩
  have hia : ∀ i, (c.order.symm i : ℕ) = k - 1 → i = a :=
    fun i hi => c.order.symm.injective (Fin.ext (by rw [hi, ha]))
  have hib : ∀ i, (c.order.symm i : ℕ) = k → i = b :=
    fun i hi => c.order.symm.injective (Fin.ext (by rw [hi, hb2]))
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hinj : (c'.order.symm a : ℕ) ≠ c'.order.symm b :=
    fun h => hab (c'.order.symm.injective (Fin.ext h))
  have hca := hcases a
  have hcb := hcases b
  rcases (show (c'.order.symm a : ℕ) = k - 1 ∨ (c'.order.symm a : ℕ) = k by omega) with h1 | h1
  · have h2 : (c'.order.symm b : ℕ) = k := by omega
    left
    refine ext' hb (order_eq_of_symm ?_) hs
    intro i; apply Fin.ext
    by_cases h4 : (c.order.symm i : ℕ) = k - 1
    · rw [hia i h4]; omega
    · by_cases h5 : (c.order.symm i : ℕ) = k
      · rw [hib i h5]; omega
      · rcases hcases i with h3 | h3
        · exact h3
        · omega
  · have h2 : (c'.order.symm b : ℕ) = k - 1 := by omega
    right
    refine ext' hb (order_eq_of_symm ?_) hs
    intro i; apply Fin.ext
    rw [swapAt_order_symm, swap_val hk0 hkN]
    by_cases h4 : (c.order.symm i : ℕ) = k - 1
    · rw [hia i h4, ite_eq_left ha]; exact h1
    · by_cases h5 : (c.order.symm i : ℕ) = k
      · rw [hib i h5, ite_eq_right (by omega), ite_eq_left hb2]; exact h2
      · rw [ite_eq_right h4, ite_eq_right h5]
        rcases hcases i with h3 | h3
        · exact h3
        · omega

theorem facet_subset_iff {c c' : Cell κ} {k : Fin (Fintype.card κ + 1)} :
    c.facet k ⊆ c'.verts ↔ ∀ j, j ≠ k → c'.vertex j = c.vertex j := by
  constructor
  · intro h j hj
    obtain ⟨j', hj'⟩ := mem_verts.1 (h (c.vertex_mem_facet hj))
    rw [← hj', eq_of_vertex_eq hj']
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := mem_facet.1 hx
    rw [← h j hj]
    exact c'.vertex_mem_verts j

theorem nbr_ne (c : Cell κ) (hN : 0 < Fintype.card κ) (k : Fin (Fintype.card κ + 1)) :
    c.nbr k ≠ c := by
  by_cases hk0 : (k : ℕ) = 0
  · rw [nbr_of_eq_zero c hk0]
    intro h
    obtain ⟨a, ha⟩ : ∃ a, (c.order.symm a : ℕ) = 0 := ⟨c.order ⟨0, hN⟩, by simp⟩
    have := congrFun (congrArg Cell.sign h) a
    simp only [shiftFirst, ha, ite_true] at this
    exact units_ne_neg _ this.symm
  by_cases hkN : (k : ℕ) = Fintype.card κ
  · rw [nbr_of_eq_card c hk0 hkN]
    intro h
    obtain ⟨b, hb⟩ : ∃ b, (c.order.symm b : ℕ) + 1 = Fintype.card κ :=
      ⟨c.order ⟨Fintype.card κ - 1, by omega⟩, by simp; omega⟩
    have := congrFun (congrArg Cell.sign h) b
    simp only [flipLast, hb, ite_true] at this
    exact units_ne_neg _ this.symm
  · have hk := k.isLt
    rw [nbr_of_lt c hk0 (by omega)]
    intro h
    obtain ⟨a, ha⟩ : ∃ a, (c.order.symm a : ℕ) = k - 1 := ⟨c.order ⟨k - 1, by omega⟩, by simp⟩
    have := congrArg (fun c : Cell κ => ((c.order.symm a : Fin _) : ℕ)) h
    simp only [swapAt_order_symm] at this
    rw [swap_val (by omega) (by omega), ite_eq_left ha] at this
    omega

theorem nbr_vertex (c : Cell κ) (k : Fin (Fintype.card κ + 1)) {j : Fin (Fintype.card κ + 1)}
    (hj : j ≠ k) : (c.nbr k).vertex j = c.vertex j := by
  have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
  by_cases hk0 : (k : ℕ) = 0
  · rw [nbr_of_eq_zero c hk0, shiftFirst_vertex c (by omega)]
  by_cases hkN : (k : ℕ) = Fintype.card κ
  · rw [nbr_of_eq_card c hk0 hkN, flipLast_vertex c (by omega)]
  · have hk := k.isLt
    rw [nbr_of_lt c hk0 (by omega), swapAt_vertex c (by omega) (by omega) hj']

theorem eq_or_eq_nbr {c c' : Cell κ} (hN : 0 < Fintype.card κ) {k : Fin (Fintype.card κ + 1)}
    (h : c.facet k ⊆ c'.verts) : c' = c ∨ c' = c.nbr k := by
  rw [facet_subset_iff] at h
  by_cases hk0 : (k : ℕ) = 0
  · rw [nbr_of_eq_zero c hk0]
    exact eq_or_eq_shiftFirst hN fun j hj => h j fun h' => hj (h' ▸ hk0)
  by_cases hkN : (k : ℕ) = Fintype.card κ
  · rw [nbr_of_eq_card c hk0 hkN]
    exact eq_or_eq_flipLast hN fun j hj => h j fun h' => hj (h' ▸ hkN)
  · have hk := k.isLt
    rw [nbr_of_lt c hk0 (by omega)]
    exact eq_or_eq_swapAt (by omega) (by omega) fun j hj => h j fun h' => hj (h' ▸ rfl)

/-- (J3) Facet pairing: every facet of a cell lies in exactly one other cell. -/
theorem exists_unique_neighbor [Nonempty κ] (c : Cell κ) (k : Fin (Fintype.card κ + 1)) :
    ∃ c' : Cell κ, c' ≠ c ∧ c.facet k ⊆ c'.verts ∧
      ∀ c'' : Cell κ, c.facet k ⊆ c''.verts → c'' = c ∨ c'' = c' := by
  have hN : 0 < Fintype.card κ := Fintype.card_pos
  exact ⟨c.nbr k, c.nbr_ne hN k, facet_subset_iff.2 fun j hj => c.nbr_vertex k hj,
    fun c'' h => eq_or_eq_nbr hN h⟩

theorem exists_facet_eq' (c : Cell κ) (τ : Finset (κ → ℤ)) (hτ : τ.card = Fintype.card κ)
    (h : τ ⊆ c.verts) : ∃ k, τ = c.facet k := by
  obtain ⟨x, hx, hxτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := τ) (t := c.verts)
    (by rw [hτ, card_verts]; omega)
  obtain ⟨k, rfl⟩ := mem_verts.1 hx
  refine ⟨k, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy; exact Finset.mem_erase.2 ⟨fun h' => hxτ (h' ▸ hy), h hy⟩
  · rw [card_facet, hτ]

/-- (J3') Any set of `card κ` lattice points lies in at most two cells. -/
theorem at_most_two_cells [Nonempty κ] (τ : Finset (κ → ℤ)) (hτ : τ.card = Fintype.card κ)
    (c₁ c₂ c₃ : Cell κ) (h₁ : τ ⊆ c₁.verts) (h₂ : τ ⊆ c₂.verts) (h₃ : τ ⊆ c₃.verts) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  obtain ⟨k, rfl⟩ := exists_facet_eq' c₁ τ hτ h₁
  have hN : 0 < Fintype.card κ := Fintype.card_pos
  rcases eq_or_eq_nbr hN h₂ with h | h
  · exact Or.inl h.symm
  rcases eq_or_eq_nbr hN h₃ with h' | h'
  · exact Or.inr (Or.inl h'.symm)
  · exact Or.inr (Or.inr (h.trans h'.symm))

/-- A `card κ`-subset of the vertex set of a cell is one of its facets. -/
theorem exists_facet_eq (c : Cell κ) (τ : Finset (κ → ℤ)) (hτ : τ.card = Fintype.card κ)
    (h : τ ⊆ c.verts) : ∃ k, τ = c.facet k := by
  exact exists_facet_eq' c τ hτ h

/-- (J4) If the neighbour across a facet leaves the box, the facet lies in a bounding
hyperplane of the box. -/
theorem facet_subset_boundary_of_neighbor_not_inBox [Nonempty κ] (c c' : Cell κ)
    (k : Fin (Fintype.card κ + 1)) (lo hi : κ → ℤ) (hc : c.InBox lo hi) (hne : c' ≠ c)
    (hsub : c.facet k ⊆ c'.verts) (hc' : ¬ c'.InBox lo hi) :
    ∃ i, (∀ x ∈ c.facet k, x i = 2 * lo i) ∨ (∀ x ∈ c.facet k, x i = 2 * hi i) := by
  have hN : 0 < Fintype.card κ := Fintype.card_pos
  have hbox : ∀ j i, 2 * lo i ≤ c.vertex j i ∧ c.vertex j i ≤ 2 * hi i :=
    fun j i => hc _ (c.vertex_mem_verts j) i
  rcases eq_or_eq_nbr hN hsub with rfl | rfl
  · exact absurd rfl hne
  have hk := k.isLt
  by_cases hk0 : (k : ℕ) = 0
  · rw [nbr_of_eq_zero c hk0] at hc'
    exfalso; apply hc'
    intro x hx i
    obtain ⟨j, rfl⟩ := mem_verts.1 hx
    by_cases hj : (j : ℕ) = 0
    · obtain rfl : j = 0 := Fin.ext hj
      rw [shiftFirst_vertex_zero]
      split_ifs with hi
      · have h1 := hbox 0 i
        have h2 := hbox ⟨1, by omega⟩ i
        simp only [vertex_apply, hi, Fin.val_zero, lt_irrefl, ite_false, zero_lt_one,
          ite_true] at h1 h2 ⊢
        rcases units_val_eq_or (c.sign i) with hs | hs <;> omega
      · simpa using hbox 0 i
    · rw [shiftFirst_vertex c hj]; exact hbox j i
  by_cases hkN : (k : ℕ) = Fintype.card κ
  · rw [nbr_of_eq_card c hk0 hkN] at hc'
    have hfac : ∀ i, (c.order.symm i : ℕ) + 1 = Fintype.card κ →
        ∀ x ∈ c.facet k, x i = 2 * c.base i := by
      intro i hi x hx
      obtain ⟨j, hj, rfl⟩ := mem_facet.1 hx
      have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      have := j.isLt
      rw [vertex_apply, ite_eq_right (by omega), add_zero]
    by_contra hcon
    push Not at hcon
    apply hc'
    intro x hx i
    obtain ⟨j, rfl⟩ := mem_verts.1 hx
    by_cases hj : (j : ℕ) = Fintype.card κ
    · obtain rfl : j = Fin.last _ := Fin.ext hj
      rw [flipLast_vertex_last]
      split_ifs with hi
      · obtain ⟨⟨x1, hx1, hx1'⟩, ⟨x2, hx2, hx2'⟩⟩ := hcon i
        rw [hfac i hi x1 hx1] at hx1'
        rw [hfac i hi x2 hx2] at hx2'
        have h0 := hbox 0 i
        simp only [vertex_apply, Fin.val_zero, Nat.not_lt_zero, ite_false, add_zero] at h0
        rw [vertex_apply, ite_eq_left (by simp)]
        rcases units_val_eq_or (c.sign i) with hs | hs <;> omega
      · simpa using hbox (Fin.last _) i
    · rw [flipLast_vertex c hj]; exact hbox j i
  · rw [nbr_of_lt c hk0 (by omega)] at hc'
    exfalso; apply hc'
    intro x hx i
    obtain ⟨j, rfl⟩ := mem_verts.1 hx
    by_cases hj : (j : ℕ) = k
    · obtain rfl : j = ⟨k, by omega⟩ := Fin.ext hj
      rcases swapAt_vertex_mid c (k := k) (by omega) (by omega) i with h | h <;> rw [h] <;> exact hbox _ i
    · rw [swapAt_vertex c (by omega) (by omega) hj]; exact hbox j i

/-- (J5) If a facet lies in an even coordinate hyperplane `x i = 2 a`, the two cells containing
it lie strictly on opposite sides: one has a vertex with `x i = 2a + 1`, the other one with
`x i = 2a - 1`. -/
theorem opposite_sides_of_facet_subset_hyperplane [Nonempty κ] (c c' : Cell κ)
    (k : Fin (Fintype.card κ + 1)) (i : κ) (a : ℤ) (hfac : ∀ x ∈ c.facet k, x i = 2 * a)
    (hne : c' ≠ c) (hsub : c.facet k ⊆ c'.verts) :
    ∃ x ∈ c.verts, ∃ x' ∈ c'.verts, (x i - 2 * a) * (x' i - 2 * a) < 0 := by
  have hN : 0 < Fintype.card κ := Fintype.card_pos
  have hpi := (c.order.symm i).isLt
  have hkN : (k : ℕ) = Fintype.card κ := by
    by_contra hk
    have := hfac _ (c.vertex_mem_facet (j := Fin.last _) (fun h => hk (by rw [← h]; simp)))
    rw [vertex_apply, ite_eq_left (by simp)] at this
    rcases units_val_eq_or (c.sign i) with hs | hs <;> omega
  rcases eq_or_eq_nbr hN hsub with rfl | rfl
  · exact absurd rfl hne
  rw [nbr_of_eq_card c (by omega) hkN]
  have h0 := hfac _ (c.vertex_mem_facet (j := 0)
    (fun h => by rw [← h] at hkN; simp at hkN; omega))
  have h1 := hfac _ (c.vertex_mem_facet (j := ⟨Fintype.card κ - 1, by omega⟩)
    (fun h => by rw [← h] at hkN; simp at hkN; omega))
  simp only [vertex_apply, Fin.val_zero, Nat.not_lt_zero, ite_false, add_zero] at h0
  simp only [vertex_apply] at h1
  have hlast : (c.order.symm i : ℕ) + 1 = Fintype.card κ := by
    split_ifs at h1 with h2
    · rcases units_val_eq_or (c.sign i) with hs | hs <;> omega
    · omega
  refine ⟨c.vertex (Fin.last _), c.vertex_mem_verts _, c.flipLast.vertex (Fin.last _),
    c.flipLast.vertex_mem_verts _, ?_⟩
  rw [flipLast_vertex_last, ite_eq_left hlast, vertex_apply, ite_eq_left (by simp)]
  have e : 2 * c.base i - 2 * a = 0 := by omega
  rcases units_val_eq_or (c.sign i) with hs | hs <;> rw [hs] <;> nlinarith

theorem vertex_coord (c : Cell κ) (j : Fin (Fintype.card κ + 1)) (i : κ) :
    c.vertex j i = 2 * c.base i ∨ c.vertex j i = 2 * c.base i + c.sign i := by
  rw [vertex_apply]; split_ifs <;> simp

/-- No cell crosses an even coordinate hyperplane. -/
theorem same_side (c : Cell κ) (i : κ) (a : ℤ) :
    (∀ x ∈ c.verts, 2 * a ≤ x i) ∨ (∀ x ∈ c.verts, x i ≤ 2 * a) := by
  have hx : ∀ x ∈ c.verts, x i = 2 * c.base i ∨ x i = 2 * c.base i + c.sign i := by
    intro x hx; obtain ⟨j, rfl⟩ := mem_verts.1 hx; exact c.vertex_coord j i
  rcases units_val_eq_or (c.sign i) with hs | hs
  · by_cases h : a ≤ c.base i
    · left; intro x hx'; rcases hx x hx' with h1 | h1 <;> omega
    · right; intro x hx'; rcases hx x hx' with h1 | h1 <;> omega
  · by_cases h : c.base i ≤ a
    · right; intro x hx'; rcases hx x hx' with h1 | h1 <;> omega
    · left; intro x hx'; rcases hx x hx' with h1 | h1 <;> omega

/-- (J9) Two vertices of a cell differ by at most one in every coordinate. -/
theorem abs_sub_le_one (c : Cell κ) {x x' : κ → ℤ} (hx : x ∈ c.verts) (hx' : x' ∈ c.verts)
    (i : κ) : |x i - x' i| ≤ 1 := by
  obtain ⟨j, rfl⟩ := mem_verts.1 hx
  obtain ⟨j', rfl⟩ := mem_verts.1 hx'
  rw [abs_le]
  rcases units_val_eq_or (c.sign i) with hs | hs <;>
    rcases c.vertex_coord j i with h1 | h1 <;> rcases c.vertex_coord j' i with h2 | h2 <;>
    constructor <;> omega

/-- (J11) Only finitely many cells lie in a given box. -/
theorem finite_inBox (lo hi : κ → ℤ) : {c : Cell κ | c.InBox lo hi}.Finite := by
  let f : Cell κ → (κ → ℤ) × (Fin (Fintype.card κ) ≃ κ) × (κ → ℤˣ) :=
    fun c => (c.base, c.order, c.sign)
  have hf : Function.Injective f := by
    intro c c' h
    simp only [f, Prod.mk.injEq] at h
    exact ext' h.1 h.2.1 h.2.2
  have hfin : (Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i)) ×ˢ
      (Set.univ : Set ((Fin (Fintype.card κ) ≃ κ) × (κ → ℤˣ)))).Finite :=
    (Set.Finite.pi fun i => Set.finite_Icc _ _).prod Set.finite_univ
  refine (hfin.preimage hf.injOn).subset ?_
  intro c hc
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, and_true,
    Set.mem_Icc, f]
  intro i
  have := hc _ (c.vertex_mem_verts 0) i
  simp only [vertex_apply, Fin.val_zero, Nat.not_lt_zero, ite_false, add_zero] at this
  omega

end Cell

/-- A signed coordinate permutation acting on lattice points. -/
def sperm (e : Equiv.Perm κ) (ε : κ → ℤˣ) (x : κ → ℤ) : κ → ℤ :=
  fun i => ((ε i : ℤˣ) : ℤ) * x (e i)

/-- (J8) The triangulation is invariant under signed coordinate permutations. -/
theorem Cell.exists_verts_eq_image_sperm (c : Cell κ) (e : Equiv.Perm κ) (ε : κ → ℤˣ) :
    ∃ c' : Cell κ, c'.verts = c.verts.image (sperm e ε) := by
  let c' : Cell κ := ⟨fun i => ε i * c.base (e i), c.order.trans e.symm,
    fun i => ε i * c.sign (e i)⟩
  have ho : ∀ i, c'.order.symm i = c.order.symm (e i) := fun i => by simp [c']
  have hv : ∀ k, c'.vertex k = sperm e ε (c.vertex k) := by
    intro k; funext i
    simp only [sperm, Cell.vertex_apply, ho]
    split_ifs <;> simp [c'] <;> ring
  refine ⟨c', ?_⟩
  simp only [Cell.verts, Finset.image_image]
  congr 1
  funext k
  exact hv k

namespace Cell

/-! ### The geometric cell -/

/-- The coordinate `t_i ∈ [0,1]` of a point `x` relative to the cell `c`:
`x i = 2 * base i + sign i * t i`. -/
def tc (c : Cell κ) (x : κ → ℝ) (i : κ) : ℝ := ((c.sign i : ℤ) : ℝ) * (x i - 2 * c.base i)

/-- Explicit description of the geometric cell: the `t`-coordinates lie in `[0,1]` and are
weakly decreasing along the order. -/
def hullSet (c : Cell κ) : Set (κ → ℝ) :=
  {x | (∀ i, 0 ≤ c.tc x i ∧ c.tc x i ≤ 1) ∧
    ∀ i j, (c.order.symm i : ℕ) ≤ c.order.symm j → c.tc x j ≤ c.tc x i}

theorem sign_mul_self (c : Cell κ) (i : κ) :
    ((c.sign i : ℤ) : ℝ) * ((c.sign i : ℤ) : ℝ) = 1 := by
  rcases units_val_eq_or (c.sign i) with h | h <;> simp [h]

theorem eq_of_tc (c : Cell κ) (x : κ → ℝ) (i : κ) :
    x i = 2 * c.base i + ((c.sign i : ℤ) : ℝ) * c.tc x i := by
  unfold tc
  linear_combination (-(x i - 2 * (c.base i : ℝ))) * c.sign_mul_self i

theorem tc_vertex (c : Cell κ) (k : Fin (Fintype.card κ + 1)) (i : κ) :
    c.tc (fun i => (c.vertex k i : ℝ)) i = if (c.order.symm i : ℕ) < k then 1 else 0 := by
  simp only [tc, vertex_apply]
  split_ifs
  · push_cast; linear_combination c.sign_mul_self i
  · push_cast; ring

theorem convex_hullSet (c : Cell κ) : Convex ℝ c.hullSet := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
  have ht : ∀ i, c.tc (a • x + b • y) i = a * c.tc x i + b * c.tc y i := by
    intro i
    simp only [tc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (2 * ((c.sign i : ℤ) : ℝ) * (c.base i : ℝ)) * hab
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [ht]
    obtain ⟨h1, h2⟩ := hx1 i
    obtain ⟨h3, h4⟩ := hy1 i
    constructor
    · exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h3)
    · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h4 hb]
  · rw [ht, ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hy2 i j hij) hb)

theorem hull_subset_hullSet (c : Cell κ) : c.hull ⊆ c.hullSet := by
  refine convexHull_min ?_ c.convex_hullSet
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, rfl⟩ := mem_verts.1 (Finset.mem_coe.1 hx)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [tc_vertex]; split_ifs <;> norm_num
  · rw [tc_vertex, tc_vertex]; split_ifs <;> first | (exfalso; omega) | norm_num

/-- Auxiliary function for the explicit convex combination. -/
def gfun {n : ℕ} (f : Fin n → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => if h : m < n then f ⟨m, h⟩ else 0

theorem gfun_succ_le {n : ℕ} (f : Fin n → ℝ) (h01 : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hmono : ∀ p q : Fin n, p ≤ q → f q ≤ f p) (m : ℕ) : gfun f (m + 1) ≤ gfun f m := by
  cases m with
  | zero =>
    simp only [gfun]
    split_ifs
    · exact (h01 _).2
    · norm_num
  | succ m =>
    simp only [gfun]
    split_ifs with h1 h2
    · exact hmono _ _ (by simp [Fin.le_def])
    · omega
    · exact (h01 _).1
    · exact le_refl _

theorem gfun_last {n : ℕ} (f : Fin n → ℝ) : gfun f (n + 1) = 0 := by
  simp [gfun]

theorem gfun_succ_of_lt {n : ℕ} (f : Fin n → ℝ) {m : ℕ} (h : m < n) :
    gfun f (m + 1) = f ⟨m, h⟩ := by
  simp [gfun, h]

theorem sum_range_ite_sub (g : ℕ → ℝ) {p n : ℕ} (hp : p ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (if p < k then g k - g (k + 1) else 0) =
      g (p + 1) - g (n + 1) := by
  induction n, hp using Nat.le_induction with
  | base =>
    rw [sub_self]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_right (by omega)]
  | succ n hpn ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_left (by omega)]
    ring

theorem hullSet_subset_hull (c : Cell κ) : c.hullSet ⊆ c.hull := by
  rintro x ⟨h01, hmono⟩
  let f : Fin (Fintype.card κ) → ℝ := fun p => c.tc x (c.order p)
  have hf01 : ∀ p, 0 ≤ f p ∧ f p ≤ 1 := fun p => h01 _
  have hfmono : ∀ p q : Fin (Fintype.card κ), p ≤ q → f q ≤ f p := by
    intro p q hpq; apply hmono; simpa using hpq
  let lam : Fin (Fintype.card κ + 1) → ℝ := fun k => gfun f k - gfun f (k + 1)
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => sub_nonneg.2 (gfun_succ_le f hf01 hfmono k)
  have hlam1 : ∑ k, lam k = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => gfun f k - gfun f (k + 1)),
      Finset.sum_range_sub', gfun_last]
    simp [gfun]
  have hsum : ∀ i, ∑ k : Fin (Fintype.card κ + 1),
      (if (c.order.symm i : ℕ) < k then lam k else 0) = c.tc x i := by
    intro i
    rw [Fin.sum_univ_eq_sum_range
        (fun k => if (c.order.symm i : ℕ) < k then gfun f k - gfun f (k + 1) else 0),
      sum_range_ite_sub _ (c.order.symm i).isLt.le, gfun_last,
      gfun_succ_of_lt f (c.order.symm i).isLt]
    simp [f]
  have hx : x = ∑ k, lam k • (fun i => (c.vertex k i : ℝ)) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have : ∀ k, lam k * (c.vertex k i : ℝ) = 2 * (c.base i : ℝ) * lam k +
        ((c.sign i : ℤ) : ℝ) * (if (c.order.symm i : ℕ) < k then lam k else 0) := by
      intro k; rw [vertex_apply]; split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hlam1, hsum i, mul_one]
    exact c.eq_of_tc x i
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => hlam0 k) hlam1 (fun k _ =>
    subset_convexHull ℝ _ (Set.mem_image_of_mem _ (Finset.mem_coe.2 (c.vertex_mem_verts k))))

/-- Explicit description of the geometric cell. -/
theorem hull_eq_hullSet (c : Cell κ) : c.hull = c.hullSet :=
  Set.Subset.antisymm c.hull_subset_hullSet c.hullSet_subset_hull

end Cell

/-- The order of a cell built from an injective position function. -/
noncomputable def orderOfPos {ι : Type*} [Fintype ι] (p : ι → Fin (Fintype.card ι))
    (hp : Function.Injective p) : Fin (Fintype.card ι) ≃ ι :=
  (Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).2 ⟨hp, by simp⟩)).symm

theorem orderOfPos_symm_apply {ι : Type*} [Fintype ι] (p : ι → Fin (Fintype.card ι))
    (hp : Function.Injective p) (i : ι) : (orderOfPos p hp).symm i = p i := by
  simp [orderOfPos]

/-- Two orders inducing comparable position functions coincide. -/
theorem order_symm_eq_of_lt_imp {o o' : Fin (Fintype.card κ) ≃ κ}
    (h : ∀ i j, (o'.symm i : ℕ) < o'.symm j → (o.symm i : ℕ) < o.symm j) (i : κ) :
    o'.symm i = o.symm i := by
  have h' : ∀ i j, ((o'.symm i : ℕ) < o'.symm j ↔ (o.symm i : ℕ) < o.symm j) := by
    intro i j
    refine ⟨h i j, fun hij => ?_⟩
    rcases lt_trichotomy (o'.symm i : ℕ) (o'.symm j) with hlt | heq | hgt
    · exact hlt
    · have := o'.symm.injective (Fin.ext heq); subst this; omega
    · have := h j i hgt; omega
  apply Fin.ext
  rw [← Cell.card_filter_symm_lt o' (o'.symm i).isLt.le,
    ← Cell.card_filter_symm_lt o (o.symm i).isLt.le]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h' j i

/-- A point of `ℝ^κ` in general position with respect to the hyperplanes
`x i = m`, `x i ± x j = m` (`m ∈ ℤ`) containing all facets of the triangulation. -/
def Generic (u : κ → ℝ) : Prop :=
  (∀ i, ∀ m : ℤ, u i ≠ m) ∧ ∀ i j, i ≠ j → ∀ m : ℤ, u i + u j ≠ m ∧ u i - u j ≠ m

/-- (J7) A generic point lies in the interior of exactly one cell. -/
theorem exists_unique_cell_of_generic (u : κ → ℝ) (hu : Generic u) :
    ∃ c : Cell κ, u ∈ interior c.hull ∧ ∀ c' : Cell κ, u ∈ c'.hull → c' = c := by
  obtain ⟨hu1, hu2⟩ := hu
  -- the even base point
  let z : κ → ℤ := fun i => ⌊u i / 2 + 1 / 2⌋
  have hz1 : ∀ i, u i - 1 < 2 * (z i : ℝ) := by
    intro i; have := Int.lt_floor_add_one (u i / 2 + 1 / 2); simp only [z]; linarith
  have hz2 : ∀ i, 2 * (z i : ℝ) ≤ u i + 1 := by
    intro i; have := Int.floor_le (u i / 2 + 1 / 2); simp only [z]; linarith
  have hz3 : ∀ i, u i - 2 * (z i : ℝ) ≠ 0 := by
    intro i h; exact hu1 i (2 * z i) (by push_cast; linarith)
  have hz4 : ∀ i, u i - 2 * (z i : ℝ) ≠ -1 := by
    intro i h; exact hu1 i (2 * z i - 1) (by push_cast; linarith)
  have hd1 : ∀ i, -1 < u i - 2 * (z i : ℝ) := fun i =>
    lt_of_le_of_ne (by linarith [hz2 i]) (Ne.symm (hz4 i))
  have hd2 : ∀ i, u i - 2 * (z i : ℝ) < 1 := fun i => by linarith [hz1 i]
  -- the signs and the weights
  let s : κ → ℤˣ := fun i => if 0 < u i - 2 * (z i : ℝ) then 1 else -1
  let w : κ → ℝ := fun i => ((s i : ℤ) : ℝ) * (u i - 2 * (z i : ℝ))
  have hw : ∀ i, 0 < w i ∧ w i < 1 := by
    intro i
    simp only [w, s]
    split_ifs with h
    · simp only [Units.val_one, Int.cast_one, one_mul]; exact ⟨h, hd2 i⟩
    · have : u i - 2 * (z i : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 h) (hz3 i)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      constructor <;> linarith [hd1 i]
  have hwinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have h2 := hu2 i j hne
    simp only [w, s] at hij
    split_ifs at hij with hi hj hj <;>
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        one_mul] at hij
    · exact (h2 (2 * z i - 2 * z j)).2 (by push_cast; linarith)
    · exact (h2 (2 * z i + 2 * z j)).1 (by push_cast; linarith)
    · exact (h2 (2 * z i + 2 * z j)).1 (by push_cast; linarith)
    · exact (h2 (2 * z i - 2 * z j)).2 (by push_cast; linarith)
  -- sorting the weights decreasingly
  let p : κ → ℕ := fun i => (Finset.univ.filter fun j => w i < w j).card
  have hp_lt : ∀ i, p i < Fintype.card κ := fun i =>
    Finset.card_lt_univ_of_notMem (x := i) (by simp)
  have hp_mono : ∀ i j, w j < w i → p i < p j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hij], by simp⟩
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linarith
  have hp_iff : ∀ i j, p i < p j ↔ w j < w i := by
    intro i j
    refine ⟨fun h => ?_, hp_mono i j⟩
    rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
    · have := hp_mono j i hlt; omega
    · have := hwinj heq; subst this; omega
    · exact hgt
  have hp_inj : Function.Injective (fun i => (⟨p i, hp_lt i⟩ : Fin (Fintype.card κ))) := by
    intro i j hij
    simp only [Fin.mk.injEq] at hij
    by_contra hne
    rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
    · have := hp_mono j i hlt; omega
    · exact hne (hwinj heq)
    · have := hp_mono i j hgt; omega
  let c : Cell κ := ⟨z, orderOfPos _ hp_inj, s⟩
  have hpos : ∀ i, (c.order.symm i : ℕ) = p i := by
    intro i; simp [c, orderOfPos_symm_apply]
  have htc : ∀ i, c.tc u i = w i := fun i => rfl
  refine ⟨c, ?_, ?_⟩
  · -- `u` lies in an open set contained in the cell
    have hcont : ∀ i, Continuous fun x : κ → ℝ => c.tc x i := by
      intro i
      show Continuous fun x : κ → ℝ => ((c.sign i : ℤ) : ℝ) * (x i - 2 * (c.base i : ℝ))
      fun_prop
    let U : Set (κ → ℝ) := {x | ∀ i, 0 < c.tc x i ∧ c.tc x i < 1} ∩
      {x | ∀ i j, (c.order.symm i : ℕ) < c.order.symm j → c.tc x j < c.tc x i}
    have hUopen : IsOpen U := by
      apply IsOpen.inter
      · simp only [Set.ofPred_forall, Set.ofPred_and]
        exact isOpen_iInter_of_finite fun i =>
          (isOpen_lt continuous_const (hcont i)).inter (isOpen_lt (hcont i) continuous_const)
      · simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
          isOpen_iInter_of_finite fun _ => isOpen_lt (hcont j) (hcont i)
    have hUsub : U ⊆ c.hull := by
      intro x hx
      rw [Cell.hull_eq_hullSet]
      refine ⟨fun i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩, fun i j hij => ?_⟩
      rcases hij.lt_or_eq with h | h
      · exact (hx.2 i j h).le
      · have : i = j := c.order.symm.injective (Fin.ext h)
        subst this; exact le_refl _
    have huU : u ∈ U := by
      refine ⟨fun i => by rw [htc]; exact hw i, fun i j hij => ?_⟩
      rw [htc, htc]
      rw [hpos, hpos] at hij
      exact (hp_iff i j).1 hij
    exact interior_maximal hUsub hUopen huU
  · -- uniqueness
    intro c' hc'
    rw [Cell.hull_eq_hullSet] at hc'
    obtain ⟨h01, hmono⟩ := hc'
    have hpos' : ∀ i, 0 < c'.tc u i ∧ c'.tc u i < 1 := by
      intro i
      have e := c'.eq_of_tc u i
      refine ⟨lt_of_le_of_ne (h01 i).1 fun h => ?_, lt_of_le_of_ne (h01 i).2 fun h => ?_⟩
      · rw [← h, mul_zero, add_zero] at e
        exact hu1 i (2 * c'.base i) (by rw [e]; push_cast; ring)
      · rw [h, mul_one] at e
        exact hu1 i (2 * c'.base i + c'.sign i) (by rw [e]; push_cast; ring)
    have hbase : ∀ i, c'.base i = z i := by
      intro i
      have e := c'.eq_of_tc u i
      obtain ⟨h0, h1⟩ := hpos' i
      have hb : u i - 1 < 2 * (c'.base i : ℝ) ∧ 2 * (c'.base i : ℝ) < u i + 1 := by
        rcases Cell.units_val_eq_or (c'.sign i) with hs | hs <;> rw [hs] at e <;> push_cast at e <;>
          constructor <;> linarith
      have h3 : ((2 * (c'.base i - z i) : ℤ) : ℝ) < 2 := by
        push_cast; linarith [hz1 i, hb.2]
      have h4 : (-2 : ℝ) < ((2 * (c'.base i - z i) : ℤ) : ℝ) := by
        push_cast; linarith [hz2 i, hb.1]
      have h3' : 2 * (c'.base i - z i) < 2 := by exact_mod_cast h3
      have h4' : -2 < 2 * (c'.base i - z i) := by exact_mod_cast h4
      omega
    have hsign : ∀ i, c'.sign i = s i := by
      intro i
      rcases Cell.units_eq_or_eq_neg (c'.sign i) (s i) with h | h
      · exact h
      · exfalso
        have h1 := (hpos' i).1
        have h2 := (hw i).1
        simp only [Cell.tc, hbase, h, Units.val_neg, Int.cast_neg] at h1
        simp only [w] at h2
        linarith
    have htc' : ∀ i, c'.tc u i = w i := by
      intro i; simp only [Cell.tc, hbase, hsign, w]
    have key : ∀ i j, (c'.order.symm i : ℕ) < c'.order.symm j →
        (c.order.symm i : ℕ) < c.order.symm j := by
      intro i j hij
      have h1 := hmono i j hij.le
      rw [htc', htc'] at h1
      have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
      have h2 : w j < w i := lt_of_le_of_ne h1 fun h => hne (hwinj h).symm
      rw [hpos, hpos]; exact hp_mono i j h2
    exact Cell.ext' (funext hbase) (Cell.order_eq_of_symm (order_symm_eq_of_lt_imp key))
      (funext hsign)

section Slice

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]

/-- Embed a point of `ℤ^κ₀` at "time" `t` into `ℤ^(Option κ₀)` (`none` is the time
coordinate). -/
def embed (t : ℤ) (x : κ₀ → ℤ) : Option κ₀ → ℤ := fun o => o.elim t x

theorem card_option_eq : Fintype.card (Option κ₀) = Fintype.card κ₀ + 1 :=
  Fintype.card_option

/-- Position function of the space-time cell above a spatial cell: time is stepped last. -/
def liftPos (c₀ : Cell κ₀) : Option κ₀ → Fin (Fintype.card (Option κ₀)) := fun o =>
  o.elim ⟨Fintype.card κ₀, by rw [card_option_eq]; omega⟩
    (fun i => ⟨c₀.order.symm i, by have := (c₀.order.symm i).isLt; rw [card_option_eq]; omega⟩)

theorem liftPos_injective (c₀ : Cell κ₀) : Function.Injective (liftPos c₀) := by
  intro o o' h
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some i' =>
      have := (c₀.order.symm i').isLt
      simp [liftPos, Fin.ext_iff] at h; omega
  | some i =>
    cases o' with
    | none =>
      have := (c₀.order.symm i).isLt
      simp [liftPos, Fin.ext_iff] at h; omega
    | some i' =>
      simp only [liftPos, Option.elim_some, Fin.mk.injEq] at h
      rw [c₀.order.symm.injective (Fin.ext h)]

/-- The space-time cell above a spatial cell at time `2a`. -/
noncomputable def liftCell (c₀ : Cell κ₀) (a : ℤ) : Cell (Option κ₀) where
  base := embed a c₀.base
  order := orderOfPos (liftPos c₀) (liftPos_injective c₀)
  sign o := o.elim 1 c₀.sign

theorem liftCell_vertex_none (c₀ : Cell κ₀) (a : ℤ) (j : Fin (Fintype.card (Option κ₀) + 1)) :
    (liftCell c₀ a).vertex j none = 2 * a + if Fintype.card κ₀ < (j : ℕ) then 1 else 0 := by
  simp [Cell.vertex_apply, liftCell, orderOfPos_symm_apply, liftPos, embed]

theorem liftCell_vertex_some (c₀ : Cell κ₀) (a : ℤ) (j : Fin (Fintype.card (Option κ₀) + 1))
    (i : κ₀) : (liftCell c₀ a).vertex j (some i) =
      c₀.vertex ⟨min (j : ℕ) (Fintype.card κ₀), by omega⟩ i := by
  have := (c₀.order.symm i).isLt
  simp only [Cell.vertex_apply, liftCell, orderOfPos_symm_apply, liftPos, embed,
    Option.elim_some]
  split_ifs <;> omega

/-- (J6a) Every cell of the spatial triangulation, placed at even time `2a`, is a facet of a
space-time cell lying in the slab `2a ≤ t ≤ 2a + 1`, whose vertices project to vertices of the
spatial cell. -/
theorem exists_cell_above (c₀ : Cell κ₀) (a : ℤ) :
    ∃ (c : Cell (Option κ₀)) (k : Fin (Fintype.card (Option κ₀) + 1)),
      c.facet k = c₀.verts.image (embed (2 * a)) ∧
      ∀ x ∈ c.verts, (x none = 2 * a ∨ x none = 2 * a + 1) ∧
        ∃ x₀ ∈ c₀.verts, ∀ i, x (some i) = x₀ i := by
  have hcard := (card_option_eq : Fintype.card (Option κ₀) = _)
  refine ⟨liftCell c₀ a, Fin.last _, ?_, ?_⟩
  · ext x
    rw [Cell.mem_facet, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : (j : ℕ) < Fintype.card (Option κ₀) :=
        lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hj (Fin.ext h)
      refine ⟨c₀.vertex ⟨j, by omega⟩, c₀.vertex_mem_verts _, ?_⟩
      funext o
      cases o with
      | none => rw [liftCell_vertex_none, ite_eq_right (by omega)]; simp [embed]
      | some i =>
        rw [liftCell_vertex_some]
        simp only [embed, Option.elim_some]
        congr 2
        omega
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j₀, rfl⟩ := Cell.mem_verts.1 hy
      have := j₀.isLt
      refine ⟨⟨j₀, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega, ?_⟩
      funext o
      cases o with
      | none => rw [liftCell_vertex_none, ite_eq_right (by simp; omega)]; simp [embed]
      | some i =>
        rw [liftCell_vertex_some]
        simp only [embed, Option.elim_some]
        congr 2
        omega
  · intro x hx
    obtain ⟨j, rfl⟩ := Cell.mem_verts.1 hx
    refine ⟨?_, c₀.vertex ⟨min (j : ℕ) (Fintype.card κ₀), by omega⟩, c₀.vertex_mem_verts _,
      fun i => liftCell_vertex_some c₀ a j i⟩
    rw [liftCell_vertex_none]
    split_ifs <;> simp

/-- (J6b) Every facet of a space-time cell lying in an even time slice `t = 2a` is a cell of
the spatial triangulation. -/
theorem exists_cell_of_facet_in_slice (c : Cell (Option κ₀))
    (k : Fin (Fintype.card (Option κ₀) + 1)) (a : ℤ) (h : ∀ x ∈ c.facet k, x none = 2 * a) :
    ∃ c₀ : Cell κ₀, c.facet k = c₀.verts.image (embed (2 * a)) := by
  have hcard := (card_option_eq : Fintype.card (Option κ₀) = _)
  have hpn := (c.order.symm none).isLt
  have hkN : (k : ℕ) = Fintype.card (Option κ₀) := by
    by_contra hk
    have := h _ (c.vertex_mem_facet (j := Fin.last _) (fun h' => hk (by rw [← h']; simp)))
    rw [Cell.vertex_apply, ite_eq_left (by simpa using hpn)] at this
    rcases Cell.units_val_eq_or (c.sign none) with hs | hs <;> omega
  have h0 := h _ (c.vertex_mem_facet (j := 0)
    (fun h' => by rw [← h'] at hkN; simp at hkN))
  have h1 := h _ (c.vertex_mem_facet (j := ⟨Fintype.card κ₀, by omega⟩)
    (fun h' => by rw [← h'] at hkN; simp at hkN))
  simp only [Cell.vertex_apply, Fin.val_zero, Nat.not_lt_zero, ite_false, add_zero] at h0
  simp only [Cell.vertex_apply] at h1
  have hnone : (c.order.symm none : ℕ) = Fintype.card κ₀ := by
    split_ifs at h1 with h2
    · rcases Cell.units_val_eq_or (c.sign none) with hs | hs <;> omega
    · omega
  have hsome : ∀ i, (c.order.symm (some i) : ℕ) < Fintype.card κ₀ := by
    intro i
    have h2 : (c.order.symm (some i) : ℕ) ≠ c.order.symm none := fun h' => by
      simpa using c.order.symm.injective (Fin.ext h')
    have h3 := (c.order.symm (some i)).isLt
    omega
  let p₀ : κ₀ → Fin (Fintype.card κ₀) := fun i => ⟨c.order.symm (some i), hsome i⟩
  have hp₀ : Function.Injective p₀ := by
    intro i i' hii
    simp only [p₀, Fin.mk.injEq] at hii
    exact Option.some_injective _ (c.order.symm.injective (Fin.ext hii))
  let c₀ : Cell κ₀ := ⟨fun i => c.base (some i), orderOfPos p₀ hp₀, fun i => c.sign (some i)⟩
  refine ⟨c₀, ?_⟩
  have hv : ∀ j₀ : Fin (Fintype.card κ₀ + 1),
      c.vertex ⟨j₀, by have := j₀.isLt; omega⟩ = embed (2 * a) (c₀.vertex j₀) := by
    intro j₀
    have := j₀.isLt
    funext o
    cases o with
    | none =>
      simp only [Cell.vertex_apply, embed, Option.elim_none, hnone]
      rw [ite_eq_right (by omega), add_zero, h0]
    | some i =>
      simp only [Cell.vertex_apply, embed, Option.elim_some, c₀, orderOfPos_symm_apply, p₀]
  ext x
  rw [Cell.mem_facet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℕ) < Fintype.card (Option κ₀) :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hj (Fin.ext (h.trans hkN.symm))
    exact ⟨c₀.vertex ⟨j, by omega⟩, c₀.vertex_mem_verts _, (hv ⟨j, by omega⟩).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j₀, rfl⟩ := Cell.mem_verts.1 hy
    have := j₀.isLt
    exact ⟨⟨j₀, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega, hv j₀⟩

end Slice

end PuseyRudolph.JOne
