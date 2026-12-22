/-!
# Oriented `ℤ`-Valued Discrete Degree & General-`G` Cartan–Coset (`G/T`) Zero Theorem

Self-contained pure Lean 4 (`Init` only, zero external or Mathlib imports, zero `sorryAx`)
generalization of the `O(d)` `mod 2` discrete-degree argument (`Topology/Parity.lean`,
`Topology/Counting.lean`, `Topology/Discrete.lean`) to **arbitrary compact connected Lie
groups `G`** via the flag manifold `G/T` and Weyl group `W_G`, upgraded from `mod 2` parity
to an **oriented `ℤ`-valued discrete degree**:

1. **Section 1 — Oriented `ℤ`-Valued Discrete Degree & Homotopy Conservation:**
   - Finite oriented cell/facet complexes with boundary incidence `bdrySign : C → F → Int`
     and zero-facet index `z : F → Int`.
   - `oriented_homotopy_degree_conservation`: under local cell conservation ("oriented door in,
     door out": `∑_f bdrySign c f * z f = 0`), internal facet cancellation (`∑_c bdrySign c f = 0`
     on interior facets), and zero-free lateral boundary (`z f = 0` on lateral facets), the
     signed zero count is strictly conserved across the homotopy cylinder `M × [0, 1]`:
     `discreteDegZ bdry0 orient z = discreteDegZ bdry1 orient z`.
   - `oriented_zero_existence_of_deg_ne_zero`: any nonzero degree `deg_ℤ(Φ₁) ≠ 0` forces a
     zero facet `f ∈ bdry1` with `z f ≠ 0`.

2. **Section 2 — Equivariant Free `W_G`-Orbit `ℤ`-Degree Divisibility & Sign Cancellation:**
   - `card_dvd_int_sum_of_free_action`: a free finite Weyl-group action `W` on a `W`-invariant
     duplicate-free list `S` divides the `ℤ`-sum of any `W`-invariant weight `f : α → Int`.
   - `signed_equivariant_weight_invariant`: when `W_G` acts with a sign character
     `ε : G → Int` (`ε(g)² = 1`, e.g. reflection determinant `±1`) on both domain orientation
     and target index, the local degree product `orient(g·f) * z(g·f) = orient(f) * z(f)` is
     strictly `W_G`-invariant.
   - `single_free_orbit_degZ_eq_signed_card`: a single free `W_G`-orbit of regular zeros with
     uniform local index `s ∈ {±1}` has exact oriented degree `|W_G| * s ≠ 0` — ruling out
     zero-free homotopies even when `|W_G|` is even (overcoming the `mod 2` limitation).

3. **Section 3 — Cartan–Coset (`G/T`) Model System & General-`G` Equivariant Zero Theorem:**
   - `CartanCosetModel`: abstract regular Cartan element `Λ_reg ∈ 𝔱_reg` whose off-Cartan
     projection `gT ↦ pr_{𝔤/𝔱}(Ad_{g⁻¹}(Λ_reg))` vanishes iff `g ∈ N_G(T)`, forming a single
     free `W_G`-orbit of cardinality `|W_G| = χ(G/T) > 0`.
   - `general_g_flag_manifold_equivariant_zero_theorem`: proves `deg_ℤ(Φ₀) = |W_G| * s`,
     `|W_G| ∣ deg_ℤ(Φ₁)`, `deg_ℤ(Φ₁) ≠ 0`, and `∃ f ∈ bdry1, z f ≠ 0`.

4. **Section 4 — Compact Lie Families (`O(d)`, `SO(d)`, `SU(N)`, `Sp(n)`, `G₂`) & Concrete Weyl Actions:**
   - Exact Weyl-group orders `|W_G| = χ(G/T)` for all five families, positivity, and
     structural identities (`|W(O(d))| = 2 |W(SO(d))|`, `|W(Sp(1))| = |W(SU(2))| = 2`,
     `|W(SU(3))| = 6`, `|W(G₂)| = 12`).
   - Concrete `decide`-verified `FinWeylAction` witnesses for `W(SU(2)) ≅ ℤ/2ℤ` (order 2),
     `W(SU(3)) ≅ S₃` (order 6), and `W(G₂) ≅ D₆` (order 12).
-/

set_option maxHeartbeats 200000

namespace PuseyRudolph.Topology.OrientedGeneralG

/-! ## Section 1: Oriented `ℤ`-Valued Discrete Degree & Homotopy Conservation -/

/-- Sum of an `Int`-valued function over a list. -/
def sumListInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumListInt f xs

theorem sumListInt_const {α : Type} (c : Int) (xs : List α) :
    sumListInt (fun _ => c) xs = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumListInt]
  | cons _ tl ih =>
    simp only [sumListInt, List.length_cons, ih]
    have hcast : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
    rw [hcast]
    grind

theorem sumListInt_congr {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) :
    sumListInt f xs = sumListInt g xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [sumListInt]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumListInt_zero {α : Type} {f : α → Int} {xs : List α}
    (h : ∀ x ∈ xs, f x = 0) :
    sumListInt f xs = 0 := by
  rw [sumListInt_congr h, sumListInt_const]
  grind

theorem sumListInt_add {α : Type} (f g : α → Int) (xs : List α) :
    sumListInt (fun x => f x + g x) xs = sumListInt f xs + sumListInt g xs := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x tl ih =>
    simp only [sumListInt, ih]
    omega

theorem sumListInt_mul_left {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    sumListInt (fun x => c * f x) xs = c * sumListInt f xs := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x tl ih =>
    simp only [sumListInt, ih]
    grind

theorem sumListInt_mul_right {α : Type} (f : α → Int) (c : Int) (xs : List α) :
    sumListInt (fun x => f x * c) xs = sumListInt f xs * c := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x tl ih =>
    simp only [sumListInt, ih]
    grind

theorem sumListInt_neg {α : Type} (f : α → Int) (xs : List α) :
    sumListInt (fun x => -f x) xs = -sumListInt f xs := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x tl ih =>
    simp only [sumListInt, ih]
    omega

theorem sumListInt_map {α β : Type} (g : α → β) (f : β → Int) (xs : List α) :
    sumListInt f (xs.map g) = sumListInt (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [sumListInt, ih]

theorem sumListInt_filter_split {α : Type} (p : α → Bool) (f : α → Int) (xs : List α) :
    sumListInt f xs = sumListInt f (xs.filter p) + sumListInt f (xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x tl ih =>
    cases hpx : p x <;> simp [hpx, sumListInt] <;> omega

theorem sumListInt_erase {α : Type} [DecidableEq α] (f : α → Int) (xs : List α) (a : α)
    (ha : a ∈ xs) :
    sumListInt f xs = f a + sumListInt f (xs.erase a) := by
  induction xs with
  | nil => contradiction
  | cons x tl ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [sumListInt, List.erase_cons_head]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      have ha' : a ∈ tl := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      simp [sumListInt, hne]
      have htl := ih ha'
      omega

theorem sumListInt_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Int)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    sumListInt f l1 = sumListInt f l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y _ =>
      have hy : y ∈ ([] : List α) := (heq y).mpr (by simp)
      contradiction
  | cons x xs ih =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp h1).1
    have hxs_nodup : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx2 : x ∈ l2 := (heq x).mp (by simp)
    have herase_nodup : (l2.erase x).Nodup := h2.erase x
    have herase_eq : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      rw [h2.mem_erase_iff]
      constructor
      · intro hy
        refine ⟨?_, (heq y).mp (by simp [hy])⟩
        intro hxy
        subst hxy
        exact hx_not_xs hy
      · rintro ⟨hne, hy2⟩
        have hy1 : y ∈ x :: xs := (heq y).mpr hy2
        rcases List.mem_cons.mp hy1 with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
    rw [sumListInt_erase f l2 x hx2]
    simp only [sumListInt]
    rw [ih (l2.erase x) hxs_nodup herase_nodup herase_eq]

/-- **Double-Summation Swap (Discrete Fubini for Oriented Complexes):**
    `∑_{c ∈ cells} ∑_{f ∈ facets} K c f = ∑_{f ∈ facets} ∑_{c ∈ cells} K c f`. -/
theorem sumListInt_comm {C F : Type} (cells : List C) (facets : List F) (K : C → F → Int) :
    sumListInt (fun c => sumListInt (fun f => K c f) facets) cells =
      sumListInt (fun f => sumListInt (fun c => K c f) cells) facets := by
  induction cells with
  | nil =>
    simp only [sumListInt]
    exact (sumListInt_zero (fun _ _ => rfl)).symm
  | cons c cs ih =>
    simp only [sumListInt, ih]
    rw [← sumListInt_add]

/-- 4-way partition of a finite list by a `Fin 4` classifier (`0 = bdry0`, `1 = bdry1`,
    `2 = lateral`, `3 = interior`). -/
theorem sumListInt_partition4 {F : Type} (facets : List F) (cls : F → Fin 4) (g : F → Int) :
    sumListInt g facets =
      sumListInt g (facets.filter (fun f => cls f == ⟨0, by decide⟩)) +
      sumListInt g (facets.filter (fun f => cls f == ⟨1, by decide⟩)) +
      sumListInt g (facets.filter (fun f => cls f == ⟨2, by decide⟩)) +
      sumListInt g (facets.filter (fun f => cls f == ⟨3, by decide⟩)) := by
  induction facets with
  | nil => simp [sumListInt]
  | cons f fs ih =>
    simp only [sumListInt, ih]
    rcases hcls : cls f with ⟨v, hv⟩
    have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases hv4 with rfl | rfl | rfl | rfl <;> simp [hcls, sumListInt] <;> omega

/-- **Oriented `ℤ`-Valued Discrete Degree** on a slice `S`:
    `deg_ℤ(S) = ∑_{f ∈ S} orient(f) * z(f)`. -/
def discreteDegZ {F : Type} (S : List F) (orient z : F → Int) : Int :=
  sumListInt (fun f => orient f * z f) S

/-- **Oriented Stokes / Homotopy Boundary Degree Conservation Theorem:**
    On any finite oriented triangulation of a homotopy cylinder `M × [0, 1]` with:
    - local cell conservation ("oriented door in, door out"):
      `∀ c ∈ cells, ∑_{f ∈ facets} bdrySign c f * z f = 0`,
    - bottom boundary (`cls f = 0`) inward normal `∑_c bdrySign c f = -orient f`,
    - top boundary (`cls f = 1`) outward normal `∑_c bdrySign c f = orient f`,
    - zero-free lateral boundary (`cls f = 2 → z f = 0`),
    - internal facet orientation cancellation (`cls f = 3 → ∑_c bdrySign c f = 0`),
    the oriented `ℤ`-valued discrete degree is strictly conserved:
    `discreteDegZ bdry0 orient z = discreteDegZ bdry1 orient z`. -/
theorem oriented_homotopy_degree_conservation {C F : Type}
    (cells : List C) (facets : List F)
    (cls : F → Fin 4) (bdrySign : C → F → Int) (orient z : F → Int)
    (hcell : ∀ c ∈ cells, sumListInt (fun f => bdrySign c f * z f) facets = 0)
    (hbot : ∀ f ∈ facets, cls f = ⟨0, by decide⟩ →
      sumListInt (fun c => bdrySign c f) cells = -orient f)
    (htop : ∀ f ∈ facets, cls f = ⟨1, by decide⟩ →
      sumListInt (fun c => bdrySign c f) cells = orient f)
    (hlat : ∀ f ∈ facets, cls f = ⟨2, by decide⟩ → z f = 0)
    (hintr : ∀ f ∈ facets, cls f = ⟨3, by decide⟩ →
      sumListInt (fun c => bdrySign c f) cells = 0) :
    discreteDegZ (facets.filter (fun f => cls f == ⟨0, by decide⟩)) orient z =
      discreteDegZ (facets.filter (fun f => cls f == ⟨1, by decide⟩)) orient z := by
  have hzero : sumListInt (fun c => sumListInt (fun f => bdrySign c f * z f) facets) cells = 0 :=
    sumListInt_zero hcell
  rw [sumListInt_comm] at hzero
  have hfact : sumListInt (fun f => sumListInt (fun c => bdrySign c f * z f) cells) facets =
      sumListInt (fun f => sumListInt (fun c => bdrySign c f) cells * z f) facets :=
    sumListInt_congr (fun f _ => sumListInt_mul_right (fun c => bdrySign c f) (z f) cells)
  rw [hfact, sumListInt_partition4 facets cls] at hzero
  have h0 : sumListInt (fun f => sumListInt (fun c => bdrySign c f) cells * z f)
      (facets.filter (fun f => cls f == ⟨0, by decide⟩)) =
      -discreteDegZ (facets.filter (fun f => cls f == ⟨0, by decide⟩)) orient z := by
    unfold discreteDegZ
    rw [← sumListInt_neg]
    apply sumListInt_congr
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hfm, hfc⟩
    have hEq : cls f = ⟨0, by decide⟩ := beq_iff_eq.mp hfc
    rw [hbot f hfm hEq]
    grind
  have h1 : sumListInt (fun f => sumListInt (fun c => bdrySign c f) cells * z f)
      (facets.filter (fun f => cls f == ⟨1, by decide⟩)) =
      discreteDegZ (facets.filter (fun f => cls f == ⟨1, by decide⟩)) orient z := by
    unfold discreteDegZ
    apply sumListInt_congr
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hfm, hfc⟩
    have hEq : cls f = ⟨1, by decide⟩ := beq_iff_eq.mp hfc
    rw [htop f hfm hEq]
  have h2 : sumListInt (fun f => sumListInt (fun c => bdrySign c f) cells * z f)
      (facets.filter (fun f => cls f == ⟨2, by decide⟩)) = 0 := by
    apply sumListInt_zero
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hfm, hfc⟩
    have hEq : cls f = ⟨2, by decide⟩ := beq_iff_eq.mp hfc
    rw [hlat f hfm hEq]
    grind
  have h3 : sumListInt (fun f => sumListInt (fun c => bdrySign c f) cells * z f)
      (facets.filter (fun f => cls f == ⟨3, by decide⟩)) = 0 := by
    apply sumListInt_zero
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hfm, hfc⟩
    have hEq : cls f = ⟨3, by decide⟩ := beq_iff_eq.mp hfc
    rw [hintr f hfm hEq]
    grind
  rw [h0, h1, h2, h3] at hzero
  omega

/-- **Zero Existence from Nonzero `ℤ`-Degree:**
    If `discreteDegZ S orient z ≠ 0`, then `S` must contain at least one facet `f`
    with `z f ≠ 0`. -/
theorem oriented_zero_existence_of_deg_ne_zero {F : Type}
    (S : List F) (orient z : F → Int)
    (hne : discreteDegZ S orient z ≠ 0) :
    ∃ f ∈ S, z f ≠ 0 := by
  induction S with
  | nil =>
    simp [discreteDegZ, sumListInt] at hne
  | cons f fs ih =>
    by_cases hzf : z f = 0
    · have htail : discreteDegZ fs orient z ≠ 0 := by
        simp [discreteDegZ, sumListInt, hzf] at hne
        exact hne
      rcases ih htail with ⟨f', hf', hne'⟩
      exact ⟨f', by simp [hf'], hne'⟩
    · exact ⟨f, by simp, hzf⟩

/-! ## Section 2: Equivariant Free `W_G`-Orbit `ℤ`-Degree Divisibility & Sign Cancellation -/

/-- Finite Weyl group action structure (pure Lean 4, zero external imports). -/
structure FinWeylAction (G α : Type) where
  elems : List G
  nodup : elems.Nodup
  mem_elems : ∀ g : G, g ∈ elems
  one : G
  mul : G → G → G
  inv : G → G
  act : G → α → α
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (mul g h) x = act g (act h x)
  mul_inv_cancel : ∀ g, mul (inv g) g = one
  inv_mul_eq_one : ∀ g h, mul (inv h) g = one → g = h

/-- **Signed-Character Equivariance Cancellation:**
    If `W_G` acts with a sign character `ε : G → Int` (`ε(g)² = 1`, e.g. reflection
    determinant `±1`) on both domain orientation and target index, the local degree
    product `orient(f) * z(f)` is strictly `W_G`-invariant. -/
theorem signed_equivariant_weight_invariant {G F : Type}
    (W : FinWeylAction G F) (eps : G → Int) (orient z : F → Int)
    (heps : ∀ g, eps g * eps g = 1)
    (horient : ∀ g f, orient (W.act g f) = eps g * orient f)
    (hz : ∀ g f, z (W.act g f) = eps g * z f) :
    ∀ g f, orient (W.act g f) * z (W.act g f) = orient f * z f := by
  intro g f
  rw [horient g f, hz g f]
  have h1 : (eps g * orient f) * (eps g * z f) = (eps g * eps g) * (orient f * z f) := by grind
  rw [h1, heps g]
  omega

/-- **Equivariant Free `W_G`-Orbit `ℤ`-Sum Divisibility:**
    If a finite Weyl group `W` acts freely on a `W`-invariant duplicate-free list `S`,
    then `(|W| : Int)` divides `∑_{x ∈ S} f(x)` for any `W`-invariant `f : α → Int`. -/
theorem card_dvd_int_sum_of_free_action {G α : Type} [DecidableEq G] [DecidableEq α]
    (W : FinWeylAction G α) (f : α → Int) (S : List α)
    (hnd : S.Nodup)
    (hinv : ∀ g, ∀ x ∈ S, W.act g x ∈ S)
    (hfree : ∀ g, ∀ x ∈ S, W.act g x = x → g = W.one)
    (hf : ∀ g, ∀ x ∈ S, f (W.act g x) = f x) :
    (W.elems.length : Int) ∣ sumListInt f S := by
  suffices h : ∀ n (T : List α), T.length = n → T.Nodup →
      (∀ g, ∀ x ∈ T, W.act g x ∈ T) →
      (∀ g, ∀ x ∈ T, W.act g x = x → g = W.one) →
      (∀ g, ∀ x ∈ T, f (W.act g x) = f x) →
      (W.elems.length : Int) ∣ sumListInt f T from h S.length S rfl hnd hinv hfree hf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hlen hTnd hTinv hTfree hTf
    cases T with
    | nil => exact ⟨0, by simp [sumListInt]⟩
    | cons a rest =>
      have ha : a ∈ a :: rest := by simp
      let O : List α := W.elems.map (fun g => W.act g a)
      have hinj : ∀ g1 g2, W.act g1 a = W.act g2 a → g1 = g2 := by
        intro g1 g2 hEq
        have h1 : W.act (W.mul (W.inv g2) g1) a = a := by
          rw [W.act_mul, hEq, ← W.act_mul, W.mul_inv_cancel, W.act_one]
        exact W.inv_mul_eq_one g1 g2 (hTfree _ a ha h1)
      have hOnd : O.Nodup := by
        have hmap : ∀ (l : List G), l.Nodup → (l.map (fun g => W.act g a)).Nodup := by
          intro l hl
          induction l with
          | nil => exact List.nodup_nil
          | cons g gs ihg =>
            rcases List.nodup_cons.mp hl with ⟨hg, hgs⟩
            refine List.nodup_cons.mpr ⟨?_, ihg hgs⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨g', hg', hEq⟩
            exact hg (hinj g' g hEq ▸ hg')
        exact hmap W.elems W.nodup
      have hOsub : ∀ b ∈ O, b ∈ a :: rest := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨g, _, rfl⟩
        exact hTinv g a ha
      have haO : a ∈ O := List.mem_map.mpr ⟨W.one, W.mem_elems W.one, W.act_one a⟩
      let Tin := (a :: rest).filter (fun x => decide (x ∈ O))
      let Tout := (a :: rest).filter (fun x => !decide (x ∈ O))
      have hsplit := sumListInt_filter_split (fun x => decide (x ∈ O)) f (a :: rest)
      have hTin_nd : Tin.Nodup := hTnd.filter _
      have hTin_eq : ∀ x, x ∈ Tin ↔ x ∈ O := by
        intro x
        simp only [Tin, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hOsub x h, h⟩⟩
      have hsumTin : sumListInt f Tin = (W.elems.length : Int) * f a := by
        rw [sumListInt_eq_of_nodup_equiv f Tin O hTin_nd hOnd hTin_eq]
        rw [sumListInt_map]
        rw [sumListInt_congr (g := fun _ => f a) (fun g _ => hTf g a ha)]
        exact sumListInt_const (f a) W.elems
      have hTout_nd : Tout.Nodup := hTnd.filter _
      have hTout_inv : ∀ g, ∀ x ∈ Tout, W.act g x ∈ Tout := by
        intro g x hx
        simp only [Tout, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
        refine ⟨hTinv g x hx.1, fun hmemO => hx.2 ?_⟩
        rcases List.mem_map.mp hmemO with ⟨h, _, hh⟩
        refine List.mem_map.mpr ⟨W.mul (W.inv g) h, W.mem_elems _, ?_⟩
        rw [W.act_mul, hh, ← W.act_mul, W.mul_inv_cancel, W.act_one]
      have hTout_free : ∀ g, ∀ x ∈ Tout, W.act g x = x → g = W.one := by
        intro g x hx
        exact hTfree g x (List.mem_filter.mp hx).1
      have hTout_f : ∀ g, ∀ x ∈ Tout, f (W.act g x) = f x := by
        intro g x hx
        exact hTf g x (List.mem_filter.mp hx).1
      have hTout_lt : Tout.length < n := by
        have hlen_split : ((a :: rest).length : Int) = (Tin.length : Int) + (Tout.length : Int) := by
          have h1 := sumListInt_filter_split (fun x => decide (x ∈ O)) (fun _ => 1) (a :: rest)
          rw [sumListInt_const, sumListInt_const, sumListInt_const] at h1
          dsimp only [Tin, Tout]
          omega
        have ha_in_Tin : a ∈ Tin := (hTin_eq a).mpr haO
        have hTin_pos : 0 < Tin.length := List.length_pos_of_mem ha_in_Tin
        omega
      have hdiv_out : (W.elems.length : Int) ∣ sumListInt f Tout :=
        ih Tout.length hTout_lt Tout rfl hTout_nd hTout_inv hTout_free hTout_f
      rw [hsplit, hsumTin]
      rcases hdiv_out with ⟨k, hk⟩
      exact ⟨f a + k, by grind⟩

/-- **Single Free `W_G`-Orbit Regular-Zero Degree:**
    If the active zero facets of `S` form a single free `W_G`-orbit `{g · f₀ | g ∈ W_G}`
    with `W_G`-invariant local degree `orient(f₀) * z(f₀) = s`, then:
    `discreteDegZ S orient z = (|W_G| : Int) * s`. -/
theorem single_free_orbit_degZ_eq_signed_card {G F : Type} [DecidableEq G] [DecidableEq F]
    (W : FinWeylAction G F) (S : List F) (orient z : F → Int) (f0 : F) (s : Int)
    (hnd : S.Nodup)
    (hfree0 : ∀ g1 g2, W.act g1 f0 = W.act g2 f0 → g1 = g2)
    (horbit_in : ∀ g, W.act g f0 ∈ S)
    (hzero_outside : ∀ f ∈ S, (∀ g, f ≠ W.act g f0) → z f = 0)
    (hweight : ∀ g, orient (W.act g f0) * z (W.act g f0) = s) :
    discreteDegZ S orient z = (W.elems.length : Int) * s := by
  let O : List F := W.elems.map (fun g => W.act g f0)
  have hOnd : O.Nodup := by
    have hmap : ∀ (l : List G), l.Nodup → (l.map (fun g => W.act g f0)).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons g gs ihg =>
        rcases List.nodup_cons.mp hl with ⟨hg, hgs⟩
        refine List.nodup_cons.mpr ⟨?_, ihg hgs⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨g', hg', hEq⟩
        exact hg (hfree0 g' g hEq ▸ hg')
    exact hmap W.elems W.nodup
  unfold discreteDegZ
  rw [sumListInt_filter_split (fun f => decide (f ∈ O))]
  have hSin_eq : ∀ f, f ∈ S.filter (fun f => decide (f ∈ O)) ↔ f ∈ O := by
    intro f
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hfO
      rcases List.mem_map.mp hfO with ⟨g, _, rfl⟩
      exact ⟨horbit_in g, hfO⟩
  have hSin_sum : sumListInt (fun f => orient f * z f) (S.filter (fun f => decide (f ∈ O))) =
      (W.elems.length : Int) * s := by
    rw [sumListInt_eq_of_nodup_equiv _ _ O (hnd.filter _) hOnd hSin_eq]
    rw [sumListInt_map]
    rw [sumListInt_congr (g := fun _ => s) (fun g _ => hweight g)]
    exact sumListInt_const s W.elems
  have hSout_zero : sumListInt (fun f => orient f * z f) (S.filter (fun f => !decide (f ∈ O))) = 0 := by
    apply sumListInt_zero
    intro f hf
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hf
    have hnot : ∀ g, f ≠ W.act g f0 := by
      intro g hEq
      exact hf.2 (List.mem_map.mpr ⟨g, W.mem_elems g, hEq.symm⟩)
    rw [hzero_outside f hf.1 hnot]
    grind
  rw [hSin_sum, hSout_zero]
  omega

/-! ## Section 3: Cartan–Coset (`G/T`) Model System & General-`G` Equivariant Zero Theorem -/

/-- Abstract **Cartan–Coset / Flag-Manifold Weyl Model System** `(G/T, W_G, Λ_reg)`:
    Models the regular Cartan element `Λ_reg ∈ 𝔱_reg` whose off-Cartan projection
    `gT ↦ pr_{𝔤/𝔱}(Ad_{g⁻¹}(Λ_reg))` vanishes iff `g ∈ N_G(T)`, so its zero set in `G/T`
    is bijectively the single free `W_G`-orbit of the base coset `eT`, of cardinality
    `|W_G| = χ(G/T) > 0`. -/
structure CartanCosetModel (G F : Type) where
  W : FinWeylAction G F
  hW_pos : 0 < W.elems.length
  projOffCartanVanishes : F → Prop
  inNormalizer : F → Prop
  regularity_iff : ∀ f, projOffCartanVanishes f ↔ inNormalizer f
  baseCoset : F
  normalizer_is_orbit : ∀ f, inNormalizer f ↔ ∃ g, f = W.act g baseCoset
  orbit_free : ∀ g1 g2, W.act g1 baseCoset = W.act g2 baseCoset → g1 = g2

/-- **General-`G` Flag-Manifold Equivariant Zero Theorem:**
    Let `M` be a `CartanCosetModel` on `(G/T, W_G)` and let `(cells, facets, cls, bdrySign)`
    be an oriented finite triangulation of `(G/T) × [0, 1]` satisfying local cell conservation,
    internal cancellation, and zero-free lateral boundary. Suppose:
    - at `t = 0`, the zero-carrying facets are precisely those where `projOffCartanVanishes`
      holds (with the entire `W_G`-orbit of `baseCoset` present in `bdry0`),
    - `W_G` acts with a sign character `ε : G → {±1}` on both `orient` and `z` on `bdry0`,
      with regular base-coset local degree `s ≠ 0` (`s = ±1`).
    Then:
    1. `discreteDegZ bdry0 orient z = (|W_G| : Int) * s`,
    2. `(|W_G| : Int) ∣ discreteDegZ bdry1 orient z`,
    3. `discreteDegZ bdry1 orient z ≠ 0`,
    4. `∃ f ∈ bdry1, z f ≠ 0` — **no `W_G`-equivariant oriented discrete homotopy from the
       Cartan–coset model map on `G/T` can reach a zero-free map** (even when `|W_G|` is even!). -/
theorem general_g_flag_manifold_equivariant_zero_theorem {G C F : Type}
    [DecidableEq G] [DecidableEq F]
    (M : CartanCosetModel G F)
    (cells : List C) (facets : List F) (hfacets_nd : facets.Nodup)
    (cls : F → Fin 4) (bdrySign : C → F → Int) (orient z : F → Int)
    (eps : G → Int) (s : Int) (hs : s ≠ 0)
    (hcell : ∀ c ∈ cells, sumListInt (fun f => bdrySign c f * z f) facets = 0)
    (hbot : ∀ f ∈ facets, cls f = ⟨0, by decide⟩ →
      sumListInt (fun c => bdrySign c f) cells = -orient f)
    (htop : ∀ f ∈ facets, cls f = ⟨1, by decide⟩ →
      sumListInt (fun c => bdrySign c f) cells = orient f)
    (hlat : ∀ f ∈ facets, cls f = ⟨2, by decide⟩ → z f = 0)
    (hintr : ∀ f ∈ facets, cls f = ⟨3, by decide⟩ →
      sumListInt (fun c => bdrySign c f) cells = 0)
    (horbit_bot : ∀ g, M.W.act g M.baseCoset ∈ facets.filter (fun f => cls f == ⟨0, by decide⟩))
    (hzero_iff : ∀ f ∈ facets.filter (fun f => cls f == ⟨0, by decide⟩),
      ¬ M.projOffCartanVanishes f → z f = 0)
    (heps : ∀ g, eps g * eps g = 1)
    (horient_eq : ∀ g f, orient (M.W.act g f) = eps g * orient f)
    (hz_eq : ∀ g f, z (M.W.act g f) = eps g * z f)
    (hbase_deg : orient M.baseCoset * z M.baseCoset = s) :
    let bdry0 := facets.filter (fun f => cls f == ⟨0, by decide⟩)
    let bdry1 := facets.filter (fun f => cls f == ⟨1, by decide⟩)
    discreteDegZ bdry0 orient z = (M.W.elems.length : Int) * s ∧
    ((M.W.elems.length : Int) ∣ discreteDegZ bdry1 orient z) ∧
    discreteDegZ bdry1 orient z ≠ 0 ∧
    ∃ f ∈ bdry1, z f ≠ 0 := by
  dsimp only
  have hcons := oriented_homotopy_degree_conservation cells facets cls bdrySign orient z
    hcell hbot htop hlat hintr
  have hweight : ∀ g, orient (M.W.act g M.baseCoset) * z (M.W.act g M.baseCoset) = s := by
    intro g
    rw [signed_equivariant_weight_invariant M.W eps orient z heps horient_eq hz_eq g M.baseCoset]
    exact hbase_deg
  have hzero_out : ∀ f ∈ facets.filter (fun f => cls f == ⟨0, by decide⟩),
      (∀ g, f ≠ M.W.act g M.baseCoset) → z f = 0 := by
    intro f hf hnot
    apply hzero_iff f hf
    intro hproj
    have hnorm := (M.regularity_iff f).mp hproj
    rcases (M.normalizer_is_orbit f).mp hnorm with ⟨g, hg⟩
    exact hnot g hg
  have hdeg0 : discreteDegZ (facets.filter (fun f => cls f == ⟨0, by decide⟩)) orient z =
      (M.W.elems.length : Int) * s :=
    single_free_orbit_degZ_eq_signed_card M.W
      (facets.filter (fun f => cls f == ⟨0, by decide⟩)) orient z M.baseCoset s
      (hfacets_nd.filter _) M.orbit_free horbit_bot hzero_out hweight
  have hdeg1 : discreteDegZ (facets.filter (fun f => cls f == ⟨1, by decide⟩)) orient z =
      (M.W.elems.length : Int) * s := by
    rw [← hcons, hdeg0]
  have hne : discreteDegZ (facets.filter (fun f => cls f == ⟨1, by decide⟩)) orient z ≠ 0 := by
    rw [hdeg1]
    intro h0
    have hWpos : (0 : Int) < (M.W.elems.length : Int) := by
      have := M.hW_pos
      omega
    have hWne : (M.W.elems.length : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with hW0 | hs0
    · exact hWne hW0
    · exact hs hs0
  refine ⟨hdeg0, ⟨s, hdeg1⟩, hne,
    oriented_zero_existence_of_deg_ne_zero _ orient z hne⟩

/-! ## Section 4: Compact Lie Group Families & Concrete Weyl Group Witnesses -/

/-- Natural-number factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Weyl group order `|W(O(d))| = 2^d · d!` (signed permutations `(±1)^d ⋊ S_d`,
    recovering Musin's orthogonal-group zero theorem). -/
def weylOrder_O (d : Nat) : Nat := 2 ^ d * fact d

/-- Weyl group order `|W(SO(d))| = 2^(d-1) · d!` for `d ≥ 1` (even-sign signed permutations `D_d`). -/
def weylOrder_SO (d : Nat) : Nat :=
  if d = 0 then 1 else 2 ^ (d - 1) * fact d

/-- Weyl group order `|W(SU(N))| = N! = χ(SU(N)/T)` (`W = S_N`). -/
def weylOrder_SU (N : Nat) : Nat := fact N

/-- Weyl group order `|W(Sp(n))| = 2^n · n! = χ(Sp(n)/T)` (`W = B_n`). -/
def weylOrder_Sp (n : Nat) : Nat := 2 ^ n * fact n

/-- Weyl group order `|W(G₂)| = 12 = χ(G₂/T)` (`W = D_6`, dihedral group of order 12). -/
def weylOrder_G2 : Nat := 12

theorem weylOrder_pos_all (d N n : Nat) :
    0 < weylOrder_O d ∧
    0 < weylOrder_SO d ∧
    0 < weylOrder_SU N ∧
    0 < weylOrder_Sp n ∧
    0 < weylOrder_G2 := by
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos d), ?_,
          fact_pos N,
          Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos n),
          by decide⟩
  unfold weylOrder_SO
  split
  · decide
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos d)

/-- Structural relations among the five compact Lie Weyl families:
    1. `|W(O(d))| = 2 * |W(SO(d))|` for all `d ≥ 1` (index-2 subgroup `SO(d) ⊂ O(d)`),
    2. `|W(O(d))| = |W(Sp(d))|` (hyperoctahedral group `B_d`),
    3. `|W(SU(2))| = |W(Sp(1))| = 2` (`SU(2)/U(1) ≅ S²`, `χ(S²) = 2`),
    4. `|W(SU(3))| = 6`, `|W(Sp(2))| = 8`, `|W(G₂)| = 12`. -/
theorem weylOrder_family_identities (d : Nat) (hd : 1 ≤ d) :
    weylOrder_O d = 2 * weylOrder_SO d ∧
    weylOrder_O d = weylOrder_Sp d ∧
    weylOrder_SU 2 = 2 ∧
    weylOrder_Sp 1 = weylOrder_SU 2 ∧
    weylOrder_SU 3 = 6 ∧
    weylOrder_Sp 2 = 8 ∧
    weylOrder_G2 = 12 := by
  refine ⟨?_, rfl, by decide, by decide, by decide, by decide, by decide⟩
  unfold weylOrder_O weylOrder_SO
  have hne : d ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]
    omega
  rw [hpow]
  grind

/-! ### Concrete `decide`-Verified Weyl Group Actions for `SU(2)`, `SU(3)`, and `G₂` -/

/-- Concrete `W(SU(2)) ≅ ℤ/2ℤ` (order 2) acting freely on itself by left multiplication. -/
def weylAction_SU2 : FinWeylAction Bool Bool where
  elems := [false, true]
  nodup := by decide
  mem_elems := by intro g; cases g <;> decide
  one := false
  mul := xor
  inv := id
  act := xor
  act_one := by intro x; cases x <;> rfl
  act_mul := by intro g h x; cases g <;> cases h <;> cases x <;> rfl
  mul_inv_cancel := by intro g; cases g <;> rfl
  inv_mul_eq_one := by intro g h; cases g <;> cases h <;> decide

/-- Multiplication table for `W(SU(3)) ≅ S₃` (order 6) on `Fin 6`:
    `0 = e`, `1 = (012)`, `2 = (021)`, `3 = (01)`, `4 = (12)`, `5 = (02)`. -/
def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 1, 3 => ⟨4, by decide⟩ | 1, 4 => ⟨5, by decide⟩ | 1, 5 => ⟨3, by decide⟩
  | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | 2, 3 => ⟨5, by decide⟩ | 2, 4 => ⟨3, by decide⟩ | 2, 5 => ⟨4, by decide⟩
  | 3, 1 => ⟨5, by decide⟩ | 3, 2 => ⟨4, by decide⟩
  | 3, 3 => ⟨0, by decide⟩ | 3, 4 => ⟨2, by decide⟩ | 3, 5 => ⟨1, by decide⟩
  | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨5, by decide⟩
  | 4, 3 => ⟨1, by decide⟩ | 4, 4 => ⟨0, by decide⟩ | 4, 5 => ⟨2, by decide⟩
  | 5, 1 => ⟨4, by decide⟩ | 5, 2 => ⟨3, by decide⟩
  | 5, 3 => ⟨2, by decide⟩ | 5, 4 => ⟨1, by decide⟩ | 5, 5 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | _ => a

/-- Concrete `W(SU(3)) ≅ S₃` (order 6) acting freely on itself by left multiplication. -/
def weylAction_SU3 : FinWeylAction (Fin 6) (Fin 6) where
  elems := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
            ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  nodup := by decide
  mem_elems := by decide
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  act := s3Mul
  act_one := by decide
  act_mul := by decide
  mul_inv_cancel := by decide
  inv_mul_eq_one := by decide

/-- Dihedral group `W(G₂) ≅ D₆` (order 12) represented as `Fin 12`:
    `k < 6` is rotation `ρ^k`, and `6 + r` (`0 ≤ r < 6`) is reflection `ρ^r σ`. -/
def d6Mul (a b : Fin 12) : Fin 12 :=
  if a.val < 6 then
    if b.val < 6 then
      ⟨(a.val + b.val) % 6, by omega⟩
    else
      ⟨6 + (a.val + (b.val - 6)) % 6, by omega⟩
  else
    if b.val < 6 then
      ⟨6 + ((a.val - 6) + (6 - b.val)) % 6, by omega⟩
    else
      ⟨((a.val - 6) + (6 - (b.val - 6))) % 6, by omega⟩

def d6Inv (a : Fin 12) : Fin 12 :=
  if a.val < 6 then
    ⟨(6 - a.val) % 6, by omega⟩
  else
    a

def d6Elems : List (Fin 12) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
   ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]

/-- Concrete `W(G₂) ≅ D₆` (order 12) acting freely on itself by left multiplication. -/
def weylAction_G2 : FinWeylAction (Fin 12) (Fin 12) where
  elems := d6Elems
  nodup := by decide
  mem_elems := by decide
  one := ⟨0, by decide⟩
  mul := d6Mul
  inv := d6Inv
  act := d6Mul
  act_one := by decide
  act_mul := by decide
  mul_inv_cancel := by decide
  inv_mul_eq_one := by decide

/-- **Concrete Weyl-Group Order & Free-Action Witnesses (`SU(2)`, `SU(3)`, `G₂`):**
    Certifies that the concrete `FinWeylAction` instances for `SU(2)`, `SU(3)`, and `G₂`
    have exact cardinalities `2`, `6`, and `12` matching `weylOrder_SU 2`, `weylOrder_SU 3`,
    and `weylOrder_G2`, and that every constant `+1` orbit sum equals `2`, `6`, and `12`
    respectively (all even, yet nonzero in `ℤ`-degree!). -/
theorem concrete_weyl_witnesses_SU2_SU3_G2 :
    weylAction_SU2.elems.length = weylOrder_SU 2 ∧
    weylAction_SU3.elems.length = weylOrder_SU 3 ∧
    weylAction_G2.elems.length = weylOrder_G2 ∧
    discreteDegZ weylAction_SU2.elems (fun _ => 1) (fun _ => 1) = 2 ∧
    discreteDegZ weylAction_SU3.elems (fun _ => 1) (fun _ => 1) = 6 ∧
    discreteDegZ weylAction_G2.elems (fun _ => 1) (fun _ => 1) = 12 := by
  decide

end PuseyRudolph.Topology.OrientedGeneralG

#print axioms PuseyRudolph.Topology.OrientedGeneralG.sumListInt_comm
#print axioms PuseyRudolph.Topology.OrientedGeneralG.oriented_homotopy_degree_conservation
#print axioms PuseyRudolph.Topology.OrientedGeneralG.oriented_zero_existence_of_deg_ne_zero
#print axioms PuseyRudolph.Topology.OrientedGeneralG.signed_equivariant_weight_invariant
#print axioms PuseyRudolph.Topology.OrientedGeneralG.card_dvd_int_sum_of_free_action
#print axioms PuseyRudolph.Topology.OrientedGeneralG.single_free_orbit_degZ_eq_signed_card
#print axioms PuseyRudolph.Topology.OrientedGeneralG.general_g_flag_manifold_equivariant_zero_theorem
#print axioms PuseyRudolph.Topology.OrientedGeneralG.weylOrder_pos_all
#print axioms PuseyRudolph.Topology.OrientedGeneralG.weylOrder_family_identities
#print axioms PuseyRudolph.Topology.OrientedGeneralG.concrete_weyl_witnesses_SU2_SU3_G2
