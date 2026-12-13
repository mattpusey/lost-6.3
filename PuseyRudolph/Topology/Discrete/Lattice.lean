/-
The scaled lattice for the discrete degree argument: the margins and the mesh (`Params`), the
box, the cells of the space-time triangulation inside the box, the active set, and the final
configuration (`Config`) including the generic perturbation.
-/
import PuseyRudolph.Topology.Discrete.Setup

set_option linter.unusedSectionVars false

namespace PuseyRudolph.Discrete

open JOne

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]
  {G : Type*} [Group G] [Fintype G] [MulAction G (κ₀ → ℝ)] [MulAction G (Option κ₀ → ℤ)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The positive margins obtained by compactness, and the mesh exponent `a` (the lattice is
`ℤ^(Option κ₀)` scaled by `1 / 2^(a+1)`). -/
structure Params (D : Data κ₀ G V) where
  r₁ : ℝ
  r : ℝ
  eps : ℝ
  δ : ℝ
  a : ℕ
  hr₁ : 0 < r₁
  hr : 0 < r
  hrr₁ : 4 * r ≤ r₁
  heps : 0 < eps
  hδ : 0 < δ
  free : ∀ p ∈ D.Dom, D.F p = 0 → ∀ g : G, g ≠ 1 → r₁ ≤ ‖g • p.1 - p.1‖
  far : ∀ p ∈ D.Dom, (∀ z ∈ D.Zero, r ≤ dist p z) → eps ≤ ‖D.F p‖
  side : ∀ p ∈ D.Dom, ∀ i, |p.1 i| = D.R → eps ≤ ‖D.F p‖
  top : ∀ p ∈ D.Dom, p.2 = 1 → eps ≤ ‖D.F p‖
  bot : ∀ p ∈ D.Dom, p.2 = 0 → (∀ g : G, D.r₀ / 2 ≤ ‖p.1 - g • D.ustar‖) → eps ≤ ‖D.F p‖
  unif : ∀ p ∈ D.Dom, ∀ q ∈ D.Dom, dist p q < δ → dist (D.F p) (D.F q) < eps / 4
  hKδ : 1 / (2 : ℝ) ^ (a + 1) < δ
  hKr : 1 / (2 : ℝ) ^ (a + 1) < r
  hKr₀ : 1 / (2 : ℝ) ^ (a + 1) < D.r₀ / 4

namespace Params

variable {D : Data κ₀ G V} (P : Params D)

/-- The mesh scale `K = 2^(a+1)`. -/
noncomputable def K : ℝ := (2 : ℝ) ^ (P.a + 1)

/-- The mesh scale as an integer. -/
def Kz : ℤ := 2 ^ (P.a + 1)

theorem K_pos : 0 < P.K := by unfold K; positivity

theorem K_eq : P.K = (P.Kz : ℝ) := by simp [K, Kz]

theorem one_div_K_lt_δ : 1 / P.K < P.δ := P.hKδ
theorem one_div_K_lt_r : 1 / P.K < P.r := P.hKr
theorem one_div_K_lt_r₀ : 1 / P.K < D.r₀ / 4 := P.hKr₀

theorem one_div_K_lt_r₁ : 1 / P.K < P.r₁ / 4 := by
  have := P.one_div_K_lt_r; have := P.hrr₁; linarith

/-- Lower corner of the space-time box (halved). -/
def lo : Option κ₀ → ℤ := fun o => o.elim 0 (fun _ => -((D.R : ℤ) * 2 ^ P.a))

/-- Upper corner of the space-time box (halved). -/
def hi : Option κ₀ → ℤ := fun o => o.elim (2 ^ P.a) (fun _ => (D.R : ℤ) * 2 ^ P.a)

/-- Lower corner of the spatial box (halved). -/
def slo : κ₀ → ℤ := fun _ => -((D.R : ℤ) * 2 ^ P.a)

/-- Upper corner of the spatial box (halved). -/
def shi : κ₀ → ℤ := fun _ => (D.R : ℤ) * 2 ^ P.a

theorem two_mul_pow : (2 : ℤ) * 2 ^ P.a = P.Kz := by rw [Kz, pow_succ, mul_comm]

@[simp] theorem two_lo_none : 2 * P.lo none = 0 := by simp [lo]
@[simp] theorem two_hi_none : 2 * P.hi none = P.Kz := by simp [hi, two_mul_pow]
@[simp] theorem two_lo_some (i : κ₀) : 2 * P.lo (some i) = -((D.R : ℤ) * P.Kz) := by
  simp only [lo, Option.elim_some, ← two_mul_pow]; ring
@[simp] theorem two_hi_some (i : κ₀) : 2 * P.hi (some i) = (D.R : ℤ) * P.Kz := by
  simp only [hi, Option.elim_some, ← two_mul_pow]; ring
@[simp] theorem two_slo (i : κ₀) : 2 * P.slo i = -((D.R : ℤ) * P.Kz) := by
  simp only [slo, ← two_mul_pow]; ring
@[simp] theorem two_shi (i : κ₀) : 2 * P.shi i = (D.R : ℤ) * P.Kz := by
  simp only [shi, ← two_mul_pow]; ring

theorem cast_RKz : (((D.R : ℤ) * P.Kz : ℤ) : ℝ) = (D.R : ℝ) * P.K := by
  rw [K_eq]; push_cast; ring

/-- A space-time lattice point lies in the box. -/
def InB (x : Option κ₀ → ℤ) : Prop := ∀ o, 2 * P.lo o ≤ x o ∧ x o ≤ 2 * P.hi o

theorem InB_iff {x : Option κ₀ → ℤ} : P.InB x ↔ (0 ≤ x none ∧ x none ≤ P.Kz) ∧
    ∀ i, |x (some i)| ≤ (D.R : ℤ) * P.Kz := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h none; rwa [two_lo_none, two_hi_none] at this
    · have := h (some i); rw [two_lo_some, two_hi_some] at this; exact abs_le.2 this
  · rintro ⟨h0, h1⟩ o
    cases o with
    | none => rw [two_lo_none, two_hi_none]; exact h0
    | some i => rw [two_lo_some, two_hi_some]; exact abs_le.1 (h1 i)

theorem cellInBox_iff (C : Cell (Option κ₀)) : C.InBox P.lo P.hi ↔ ∀ x ∈ C.verts, P.InB x :=
  Iff.rfl

theorem spatialInBox_iff (C : Cell κ₀) :
    C.InBox P.slo P.shi ↔ ∀ x ∈ C.verts, ∀ i, |x i| ≤ (D.R : ℤ) * P.Kz := by
  unfold Cell.InBox
  simp only [two_slo, two_shi, abs_le]

theorem InB_embed_zero_iff (x : κ₀ → ℤ) :
    P.InB (embed 0 x) ↔ ∀ i, |x i| ≤ (D.R : ℤ) * P.Kz := by
  rw [InB_iff]
  simp only [embed_none, embed_some, le_refl, true_and]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by rw [Kz]; positivity, h⟩

/-- The real point `(u, s) = x / K` represented by a space-time lattice point. -/
noncomputable def pt (x : Option κ₀ → ℤ) : (κ₀ → ℝ) × ℝ :=
  (fun i => (x (some i) : ℝ) / P.K, (x none : ℝ) / P.K)

/-- The unperturbed label of a lattice point. -/
noncomputable def y₀ (x : Option κ₀ → ℤ) : V := D.F (P.pt x)

theorem y₀_eq (x : Option κ₀ → ℤ) : P.y₀ x = D.H (P.pt x).1 (P.pt x).2 := rfl

@[simp] theorem pt_fst (x : Option κ₀ → ℤ) (i : κ₀) : (P.pt x).1 i = (x (some i) : ℝ) / P.K :=
  rfl

@[simp] theorem pt_snd (x : Option κ₀ → ℤ) : (P.pt x).2 = (x none : ℝ) / P.K := rfl

theorem abs_div_K_le {t : ℤ} (ht : |t| ≤ (D.R : ℤ) * P.Kz) : |(t : ℝ) / P.K| ≤ D.R := by
  rw [abs_div, abs_of_pos P.K_pos, div_le_iff₀ P.K_pos, ← P.cast_RKz]
  exact_mod_cast ht

theorem pt_mem_Dom {x : Option κ₀ → ℤ} (hx : P.InB x) : P.pt x ∈ D.Dom := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := P.InB_iff.1 hx
  refine ⟨fun i => P.abs_div_K_le (h2 i), ?_, ?_⟩
  · exact div_nonneg (by exact_mod_cast h0) P.K_pos.le
  · rw [pt_snd, div_le_one P.K_pos, K_eq]; exact_mod_cast h1

theorem pt_smul (g : G) (x : Option κ₀ → ℤ) :
    P.pt (g • x) = (g • (P.pt x).1, (P.pt x).2) := by
  refine Prod.ext (D.smulX_div g x P.K) ?_
  simp [pt, D.smulX_none]

theorem y₀_smul (g : G) (x : Option κ₀ → ℤ) : P.y₀ (g • x) = D.ρ g (P.y₀ x) := by
  rw [y₀_eq, y₀_eq, P.pt_smul]
  exact D.hequiv _ _ _

theorem abs_units_mul (u : ℤˣ) (t : ℤ) : |(u : ℤ) * t| = |t| := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem InB_smul (g : G) {x : Option κ₀ → ℤ} (hx : P.InB x) : P.InB (g • x) := by
  obtain ⟨h0, h1⟩ := P.InB_iff.1 hx
  refine P.InB_iff.2 ⟨by rw [D.smulX_none]; exact h0, fun i => ?_⟩
  rw [D.smulX_some, abs_units_mul]
  exact h1 _

theorem norm_pt_fst_sub_le {x w : Option κ₀ → ℤ} (h : ∀ o, |x o - w o| ≤ 1) :
    ‖(P.pt x).1 - (P.pt w).1‖ ≤ 1 / P.K := by
  refine (pi_norm_le_iff_of_nonneg (by have := P.K_pos; positivity)).2 fun i => ?_
  rw [Pi.sub_apply, pt_fst, pt_fst, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos P.K_pos]
  apply div_le_div_of_nonneg_right _ P.K_pos.le
  exact_mod_cast h (some i)

theorem abs_pt_snd_sub_le {x w : Option κ₀ → ℤ} (h : ∀ o, |x o - w o| ≤ 1) :
    |(P.pt x).2 - (P.pt w).2| ≤ 1 / P.K := by
  rw [pt_snd, pt_snd, ← sub_div, abs_div, abs_of_pos P.K_pos]
  apply div_le_div_of_nonneg_right _ P.K_pos.le
  exact_mod_cast h none

theorem dist_pt_le {x w : Option κ₀ → ℤ} (h : ∀ o, |x o - w o| ≤ 1) :
    dist (P.pt x) (P.pt w) ≤ 1 / P.K := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [dist_eq_norm]; exact P.norm_pt_fst_sub_le h
  · rw [Real.dist_eq]; exact P.abs_pt_snd_sub_le h

/-- Labels at nearby lattice points of the box differ by less than `eps / 4`. -/
theorem norm_y₀_sub_lt {x w : Option κ₀ → ℤ} (hx : P.InB x) (hw : P.InB w)
    (h : ∀ o, |x o - w o| ≤ 1) : ‖P.y₀ x - P.y₀ w‖ < P.eps / 4 := by
  rw [← dist_eq_norm]
  exact P.unif _ (P.pt_mem_Dom hx) _ (P.pt_mem_Dom hw)
    (lt_of_le_of_lt (P.dist_pt_le h) P.one_div_K_lt_δ)

/-! ### Cells in the box -/

/-- The vertex sets of the cells of the space-time triangulation lying in the box. -/
noncomputable def cells : Finset (Finset (Option κ₀ → ℤ)) :=
  (Cell.finite_inBox P.lo P.hi).toFinset.image Cell.verts

theorem mem_cells {c : Finset (Option κ₀ → ℤ)} :
    c ∈ P.cells ↔ ∃ C : Cell (Option κ₀), C.InBox P.lo P.hi ∧ C.verts = c := by
  simp [cells, Set.Finite.mem_toFinset]

theorem verts_mem_cells {C : Cell (Option κ₀)} (hC : C.InBox P.lo P.hi) : C.verts ∈ P.cells :=
  P.mem_cells.2 ⟨C, hC, rfl⟩

theorem InB_of_mem_cells {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ P.cells)
    {x : Option κ₀ → ℤ} (hx : x ∈ c) : P.InB x := by
  obtain ⟨C, hC, rfl⟩ := P.mem_cells.1 hc
  exact hC x hx

theorem abs_sub_le_one_of_mem_cells {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ P.cells)
    {x w : Option κ₀ → ℤ} (hx : x ∈ c) (hw : w ∈ c) (o : Option κ₀) : |x o - w o| ≤ 1 := by
  obtain ⟨C, -, rfl⟩ := P.mem_cells.1 hc
  exact C.abs_sub_le_one hx hw o

theorem card_of_mem_cells {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ P.cells) :
    c.card = Fintype.card κ₀ + 2 := by
  obtain ⟨C, -, rfl⟩ := P.mem_cells.1 hc
  rw [C.card_verts, Fintype.card_option]

theorem smul_mem_cells (g : G) {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ P.cells) :
    c.image (fun x => g • x) ∈ P.cells := by
  obtain ⟨C, hC, rfl⟩ := P.mem_cells.1 hc
  obtain ⟨C', hC'⟩ := D.exists_verts_eq_image_smul g C
  refine P.mem_cells.2 ⟨C', fun x hx => ?_, hC'⟩
  rw [hC'] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
  exact P.InB_smul g (hC x₀ hx₀)

theorem card_filter_le_two (τ : Finset (Option κ₀ → ℤ)) (hτ : τ.card = Fintype.card κ₀ + 1) :
    (P.cells.filter (fun c => τ ⊆ c)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨c₁, c₂, c₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h
  rw [Finset.mem_filter] at h₁ h₂ h₃
  obtain ⟨C₁, -, rfl⟩ := P.mem_cells.1 h₁.1
  obtain ⟨C₂, -, rfl⟩ := P.mem_cells.1 h₂.1
  obtain ⟨C₃, -, rfl⟩ := P.mem_cells.1 h₃.1
  have hτ' : τ.card = Fintype.card (Option κ₀) := by rw [Fintype.card_option]; exact hτ
  rcases Cell.at_most_two_cells τ hτ' C₁ C₂ C₃ h₁.2 h₂.2 h₃.2 with h | h | h
  · exact h12 (by rw [h])
  · exact h13 (by rw [h])
  · exact h23 (by rw [h])

/-! ### The active set -/

/-- The lattice points of the box. -/
def box : Finset (Option κ₀ → ℤ) :=
  Fintype.piFinset (fun o => Finset.Icc (2 * P.lo o) (2 * P.hi o))

theorem mem_box {x : Option κ₀ → ℤ} : x ∈ P.box ↔ P.InB x := by
  simp [box, InB, Fintype.mem_piFinset]

open Classical in
/-- The active lattice points: those of the box whose point is `r`-close to a zero. -/
noncomputable def Act : Finset (Option κ₀ → ℤ) :=
  P.box.filter (fun x => ∃ z ∈ D.Zero, dist (P.pt x) z < P.r)

theorem mem_Act {x : Option κ₀ → ℤ} :
    x ∈ P.Act ↔ P.InB x ∧ ∃ z ∈ D.Zero, dist (P.pt x) z < P.r := by
  simp [Act, mem_box]

theorem eq_one_of_close {z : (κ₀ → ℝ) × ℝ} (hz : z ∈ D.Zero) {g : G} {v : κ₀ → ℝ}
    (h : ‖v - z.1‖ + ‖g • v - z.1‖ < P.r₁) : g = 1 := by
  by_contra hg
  have h1 := P.free z hz.1 hz.2 g hg
  have h2 : ‖g • z.1 - z.1‖ ≤ ‖v - z.1‖ + ‖g • v - z.1‖ := by
    calc ‖g • z.1 - z.1‖ ≤ ‖g • z.1 - g • v‖ + ‖g • v - z.1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖v - z.1‖ + ‖g • v - z.1‖ := by rw [D.norm_smul_sub, norm_sub_rev]
  linarith

theorem norm_fst_sub_lt_of_dist_lt {p z : (κ₀ → ℝ) × ℝ} {c : ℝ} (h : dist p z < c) :
    ‖p.1 - z.1‖ < c := by
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) h

/-- If `x` is active and `g • x` is a lattice neighbour of `x`, then `g = 1`. -/
theorem eq_one_of_near {x x' : Option κ₀ → ℤ} (hx : x ∈ P.Act) (hxx' : ∀ o, |x o - x' o| ≤ 1)
    {g : G} (h : g • x = x') : g = 1 := by
  obtain ⟨-, z, hz, hd⟩ := P.mem_Act.1 hx
  have h1 : ‖(P.pt x).1 - z.1‖ < P.r := norm_fst_sub_lt_of_dist_lt hd
  have h2 : ‖(P.pt x').1 - (P.pt x).1‖ ≤ 1 / P.K :=
    P.norm_pt_fst_sub_le (fun o => by rw [abs_sub_comm]; exact hxx' o)
  have h3 : g • (P.pt x).1 = (P.pt x').1 := by rw [← h, P.pt_smul]
  apply P.eq_one_of_close hz (v := (P.pt x).1)
  have h4 : ‖g • (P.pt x).1 - z.1‖ ≤ ‖(P.pt x').1 - (P.pt x).1‖ + ‖(P.pt x).1 - z.1‖ := by
    rw [h3]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have := P.one_div_K_lt_r
  have := P.hrr₁
  have := P.hr
  linarith

theorem smul_mem_Act (g : G) {x : Option κ₀ → ℤ} (hx : x ∈ P.Act) : g • x ∈ P.Act := by
  obtain ⟨hb, z, hz, hd⟩ := P.mem_Act.1 hx
  refine P.mem_Act.2 ⟨P.InB_smul g hb, _, D.smul_mem_Zero g hz, ?_⟩
  have : dist (P.pt (g • x)) ((g • z.1, z.2) : (κ₀ → ℝ) × ℝ) = dist (P.pt x) z := by
    rw [P.pt_smul, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_eq_norm, D.norm_smul_sub]
  rw [this]; exact hd

theorem eq_one_of_mem_Act {x : Option κ₀ → ℤ} (hx : x ∈ P.Act) {g : G} (h : g • x = x) :
    g = 1 :=
  P.eq_one_of_near hx (fun o => by simp) h

open Classical in
/-- The subsets with at most `n` points of cells all of whose vertices are active. -/
noncomputable def Ssets : Finset (Finset (Option κ₀ → ℤ)) :=
  (P.cells.filter (fun c => c ⊆ P.Act)).biUnion
    (fun c => c.powerset.filter (fun S => S.card ≤ Fintype.card κ₀))

theorem mem_Ssets {S : Finset (Option κ₀ → ℤ)} :
    S ∈ P.Ssets ↔ ∃ c ∈ P.cells, c ⊆ P.Act ∧ S ⊆ c ∧ S.card ≤ Fintype.card κ₀ := by
  simp [Ssets, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, and_assoc]

end Params

/-- The complete configuration: margins, mesh, the spatial cell `c₀` containing the scaled
model zero, the stability margins at time `0`, and the generic equivariant perturbation. -/
structure Config (D : Data κ₀ G V) where
  P : Params D
  c₀ : Cell κ₀
  hc₀ : ∀ x ∈ c₀.verts, ∀ i, |(x i : ℝ) - P.K * D.ustar i| ≤ 1
  ε₄ : ℝ
  ε₅ : ℝ
  hε₄ : 0 < ε₄
  hε₅ : 0 < ε₅
  stab₄ : ∀ y' : c₀.verts → V,
    (∀ x, ‖y' x - D.L (fun i => ((x : κ₀ → ℤ) i : ℝ) / P.K - D.ustar i)‖ < ε₄) →
      (0 : V) ∈ convexHull ℝ (Set.range y')
  stab₅ : ∀ c' : Cell κ₀, c'.InBox P.slo P.shi → c' ≠ c₀ → ∀ y' : c'.verts → V,
    (∀ x, ‖y' x - D.L (fun i => ((x : κ₀ → ℤ) i : ℝ) / P.K - D.ustar i)‖ < ε₅) →
      (0 : V) ∉ convexHull ℝ (Set.range y')
  η : (Option κ₀ → ℤ) → V
  η_equiv : ∀ (g : G) (x : Option κ₀ → ℤ), η (g • x) = D.ρ g (η x)
  η_eps : ∀ x, ‖η x‖ ≤ P.eps / 4
  η₄ : ∀ x, ‖η x‖ < ε₄
  η₅ : ∀ x, ‖η x‖ < ε₅
  η_lin : ∀ S ∈ P.Ssets,
    LinearIndependent ℝ (fun x : (S : Set (Option κ₀ → ℤ)) => P.y₀ x + η x)

end PuseyRudolph.Discrete
