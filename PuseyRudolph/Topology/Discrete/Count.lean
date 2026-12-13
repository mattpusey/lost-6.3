/-
The combinatorial core of the discrete degree argument: from a `Config`, verify the hypotheses
of the equivariant parity count and identify the boundary zero facets with the orbit of the
facet `τ₀` coming from the model zero.  This yields `2 |G| ∣ |G|`, a contradiction.
-/
import PuseyRudolph.Topology.Discrete.Lattice

set_option linter.unusedSectionVars false

namespace PuseyRudolph.Discrete

open JOne DiscreteAux

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]
  {G : Type*} [Group G] [Fintype G] [MulAction G (κ₀ → ℝ)] [MulAction G (Option κ₀ → ℤ)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem image_image_eq_range {α β W : Type*} [DecidableEq β] (S : Finset α) (e : α → β)
    (f : β → W) : f '' ((S.image e : Finset β) : Set β) = Set.range (fun x : S => f (e x)) := by
  ext v
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, rfl⟩

theorem card_image_embed (C₁ : Cell κ₀) :
    (C₁.verts.image (embed 0)).card = Fintype.card κ₀ + 1 := by
  rw [Finset.card_image_of_injective _ (embed_injective 0), C₁.card_verts]

theorem Data.smul_image_embed (D : Data κ₀ G V) (g : G) (S : Finset (κ₀ → ℤ)) :
    (S.image (embed 0)).image (fun x => g • x) =
      (S.image (sperm (D.perm g) (D.sgn g))).image (embed 0) := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext x₀
  simp only [Function.comp, D.smul_embed]

namespace Params

variable {D : Data κ₀ G V} (P : Params D)

theorem sperm_inBox {C₁ C₂ : Cell κ₀} (hC₁ : C₁.InBox P.slo P.shi) (e : Equiv.Perm κ₀)
    (ε : κ₀ → ℤˣ) (hC₂ : C₂.verts = C₁.verts.image (sperm e ε)) : C₂.InBox P.slo P.shi := by
  rw [P.spatialInBox_iff]
  intro x hx i
  rw [hC₂] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
  simp only [sperm]
  rw [abs_units_mul]
  exact (P.spatialInBox_iff C₁).1 hC₁ x₀ hx₀ _

/-- A spatial cell of the box placed at time `0` lies in exactly one space-time cell of the
box. -/
theorem time0_cell (C₁ : Cell κ₀) (hC₁ : C₁.InBox P.slo P.shi) :
    ∃ Cc : Cell (Option κ₀), Cc.InBox P.lo P.hi ∧ C₁.verts.image (embed 0) ⊆ Cc.verts ∧
      ∀ C'' : Cell (Option κ₀), C''.InBox P.lo P.hi → C₁.verts.image (embed 0) ⊆ C''.verts →
        C'' = Cc := by
  obtain ⟨Cc, k, hfac, hv⟩ := exists_cell_above C₁ 0
  rw [mul_zero] at hfac
  have hKz : (1 : ℤ) ≤ P.Kz := by
    rw [Kz]; exact one_le_pow₀ (by norm_num)
  have hbox : Cc.InBox P.lo P.hi := by
    intro x hx
    obtain ⟨ht, x₀, hx₀, hsp⟩ := hv x hx
    rw [mul_zero, zero_add] at ht
    refine P.InB_iff.2 ⟨?_, fun i => ?_⟩
    · rcases ht with h | h <;> rw [h] <;> constructor <;> omega
    · rw [hsp]; exact (P.spatialInBox_iff C₁).1 hC₁ x₀ hx₀ i
  have hsubCc : C₁.verts.image (embed 0) ⊆ Cc.verts := by
    rw [← hfac]; exact Finset.erase_subset _ _
  refine ⟨Cc, hbox, hsubCc, ?_⟩
  intro C'' hC'' hsub
  by_contra hne
  have hfac0 : ∀ x ∈ Cc.facet k, x none = 2 * 0 := by
    intro x hx
    rw [hfac] at hx
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hx
    simp
  have hsub' : Cc.facet k ⊆ C''.verts := by rw [hfac]; exact hsub
  obtain ⟨x, hx, x', hx', hneg⟩ :=
    Cell.opposite_sides_of_facet_subset_hyperplane Cc C'' k none 0 hfac0 hne hsub'
  have h1 := (hv x hx).1
  have h2 := (P.InB_iff.1 (hC'' x' hx')).1.1
  simp only [mul_zero, sub_zero, zero_add] at hneg h1
  rcases h1 with h | h
  · rw [h, zero_mul] at hneg; exact lt_irrefl _ hneg
  · rw [h, one_mul] at hneg; omega

theorem time0_boundary (C₁ : Cell κ₀) (hC₁ : C₁.InBox P.slo P.shi) :
    (∃ c ∈ P.cells, C₁.verts.image (embed 0) ⊆ c) ∧
      (P.cells.filter (fun c => C₁.verts.image (embed 0) ⊆ c)).card = 1 := by
  obtain ⟨Cc, hbox, hsub, huniq⟩ := P.time0_cell C₁ hC₁
  refine ⟨⟨Cc.verts, P.verts_mem_cells hbox, hsub⟩, Finset.card_eq_one.2 ⟨Cc.verts, ?_⟩⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hτc⟩
    obtain ⟨C'', hC'', rfl⟩ := P.mem_cells.1 hc
    rw [huniq C'' hC'' hτc]
  · rintro rfl
    exact ⟨P.verts_mem_cells hbox, hsub⟩

/-- At time `0` near `ustar` the labels are given by the affine model. -/
theorem y₀_embed_model (x : κ₀ → ℤ)
    (hx : ‖(fun i => (x i : ℝ) / P.K) - D.ustar‖ < D.r₀) :
    P.y₀ (embed 0 x) = D.L (fun i => (x i : ℝ) / P.K - D.ustar i) := by
  rw [y₀_eq]
  have h2 : (P.pt (embed 0 x)).2 = 0 := by simp
  rw [h2, D.hmodel]
  · rfl
  · intro i
    have := norm_le_pi_norm ((fun i => (x i : ℝ) / P.K) - D.ustar) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact lt_of_le_of_lt this hx

end Params

namespace Config

variable {D : Data κ₀ G V} (C : Config D)

/-- The perturbed labels. -/
noncomputable def y (x : Option κ₀ → ℤ) : V := C.P.y₀ x + C.η x

theorem y_smul (g : G) (x : Option κ₀ → ℤ) : C.y (g • x) = D.ρ g (C.y x) := by
  simp only [y, C.P.y₀_smul, C.η_equiv, map_add]

theorem norm_y_sub_y₀_lt {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ C.P.cells)
    {x w : Option κ₀ → ℤ} (hx : x ∈ c) (hw : w ∈ c) : ‖C.y w - C.P.y₀ x‖ < C.P.eps / 2 := by
  have h1 := C.P.norm_y₀_sub_lt (C.P.InB_of_mem_cells hc hw) (C.P.InB_of_mem_cells hc hx)
    (C.P.abs_sub_le_one_of_mem_cells hc hw hx)
  have h2 := C.η_eps w
  calc ‖C.y w - C.P.y₀ x‖ = ‖(C.P.y₀ w - C.P.y₀ x) + C.η w‖ := by
        congr 1; simp only [y]; abel
    _ ≤ ‖C.P.y₀ w - C.P.y₀ x‖ + ‖C.η w‖ := norm_add_le _ _
    _ < C.P.eps / 2 := by linarith

/-- If a vertex of a cell has a large unperturbed label, no subset of the cell has the origin in
the convex hull of its perturbed labels. -/
theorem zero_notMem_of_large {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ C.P.cells)
    {x : Option κ₀ → ℤ} (hx : x ∈ c) (hlarge : C.P.eps ≤ ‖C.P.y₀ x‖)
    {S : Finset (Option κ₀ → ℤ)} (hS : S ⊆ c) :
    (0 : V) ∉ convexHull ℝ (C.y '' (S : Set (Option κ₀ → ℤ))) := by
  apply zero_notMem_convexHull_of_forall_norm_sub_lt (v := C.P.y₀ x) (ρ := C.P.eps) _ hlarge
  rintro _ ⟨w, hw, rfl⟩
  have := C.norm_y_sub_y₀_lt hc hx (hS hw)
  have := C.P.heps
  linarith

theorem norm_y₀_lt_of_zero_mem {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ C.P.cells)
    {S : Finset (Option κ₀ → ℤ)} (hS : S ⊆ c)
    (h0 : (0 : V) ∈ convexHull ℝ (C.y '' (S : Set (Option κ₀ → ℤ))))
    {x : Option κ₀ → ℤ} (hx : x ∈ c) : ‖C.P.y₀ x‖ < C.P.eps := by
  by_contra h
  push Not at h
  exact C.zero_notMem_of_large hc hx h hS h0

/-- A cell having a subset with the origin in the hull of its labels is active. -/
theorem subset_Act_of_zero_mem {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ C.P.cells)
    {S : Finset (Option κ₀ → ℤ)} (hS : S ⊆ c)
    (h0 : (0 : V) ∈ convexHull ℝ (C.y '' (S : Set (Option κ₀ → ℤ)))) : c ⊆ C.P.Act := by
  intro x hx
  have hb := C.P.InB_of_mem_cells hc hx
  by_contra hA
  have hfar : ∀ z ∈ D.Zero, C.P.r ≤ dist (C.P.pt x) z := by
    intro z hz
    by_contra hlt
    push Not at hlt
    exact hA (C.P.mem_Act.2 ⟨hb, z, hz, hlt⟩)
  have := C.P.far _ (C.P.pt_mem_Dom hb) hfar
  exact absurd (C.norm_y₀_lt_of_zero_mem hc hS h0 hx) (not_lt.2 this)

theorem hgen {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ C.P.cells) {S : Finset (Option κ₀ → ℤ)}
    (hS : S ⊆ c) (hcard : S.card ≤ Fintype.card κ₀) :
    (0 : V) ∉ convexHull ℝ (C.y '' (S : Set (Option κ₀ → ℤ))) := by
  by_cases hA : c ⊆ C.P.Act
  · have hSS : S ∈ C.P.Ssets := C.P.mem_Ssets.2 ⟨c, hc, hA, hS, hcard⟩
    exact zero_notMem_convexHull_of_linearIndependent C.y (S : Set (Option κ₀ → ℤ))
      (C.η_lin S hSS)
  · intro h0
    exact hA (C.subset_Act_of_zero_mem hc hS h0)

theorem hfree {c : Finset (Option κ₀ → ℤ)} (hc : c ∈ C.P.cells)
    (h : ∃ τ : Finset (Option κ₀ → ℤ), τ ⊆ c ∧ τ.card = Fintype.card κ₀ + 1 ∧
      (0 : V) ∈ convexHull ℝ (C.y '' (τ : Set (Option κ₀ → ℤ))))
    (g : G) (x : Option κ₀ → ℤ) (hx : x ∈ c) (hgx : g • x ∈ c) : g = 1 := by
  obtain ⟨τ, hτ, -, h0⟩ := h
  exact C.P.eq_one_of_near (C.subset_Act_of_zero_mem hc hτ h0 hx)
    (C.P.abs_sub_le_one_of_mem_cells hc hx hgx) rfl

theorem zero_mem_smul (g : G) {τ : Finset (Option κ₀ → ℤ)}
    (h0 : (0 : V) ∈ convexHull ℝ (C.y '' (τ : Set (Option κ₀ → ℤ)))) :
    (0 : V) ∈ convexHull ℝ (C.y '' ((τ.image (fun x => g • x) : Finset _) :
      Set (Option κ₀ → ℤ))) := by
  have : C.y '' ((τ.image (fun x => g • x) : Finset _) : Set (Option κ₀ → ℤ)) =
      (D.ρ g) '' (C.y '' (τ : Set (Option κ₀ → ℤ))) := by
    rw [Finset.coe_image, Set.image_image, Set.image_image]
    congr 1
    funext x
    exact C.y_smul g x
  rw [this, ← LinearMap.image_convexHull]
  exact ⟨0, h0, map_zero _⟩

/-! ### The facet `τ₀` of the model zero -/

/-- The facet at time `0` given by the spatial cell containing the scaled model zero. -/
def τ₀ : Finset (Option κ₀ → ℤ) := C.c₀.verts.image (embed 0)

theorem c₀_near {x : κ₀ → ℤ} (hx : x ∈ C.c₀.verts) :
    ‖(fun i => (x i : ℝ) / C.P.K) - D.ustar‖ ≤ 1 / C.P.K := by
  have hK := C.P.K_pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h1 : (x i : ℝ) / C.P.K - D.ustar i = ((x i : ℝ) - C.P.K * D.ustar i) / C.P.K := by
    field_simp
  rw [h1, abs_div, abs_of_pos hK]
  exact div_le_div_of_nonneg_right (C.hc₀ x hx i) hK.le

theorem c₀_near' {x : κ₀ → ℤ} (hx : x ∈ C.c₀.verts) :
    ‖(fun i => (x i : ℝ) / C.P.K) - D.ustar‖ < D.r₀ := by
  have := C.c₀_near hx
  have := C.P.one_div_K_lt_r₀
  have := D.hr₀
  linarith

theorem c₀_inBox : C.c₀.InBox C.P.slo C.P.shi := by
  rw [C.P.spatialInBox_iff]
  intro x hx i
  have hK := C.P.K_pos
  have h1 := C.hc₀ x hx i
  have h2 := D.hstar i
  have h3 : |(x i : ℝ)| < (D.R : ℝ) * C.P.K + 1 := by
    have : |(x i : ℝ)| ≤ |(x i : ℝ) - C.P.K * D.ustar i| + |C.P.K * D.ustar i| := by
      have := abs_add_le ((x i : ℝ) - C.P.K * D.ustar i) (C.P.K * D.ustar i)
      simpa using this
    rw [abs_mul, abs_of_pos hK] at this
    nlinarith
  have h4 : ((|x i| : ℤ) : ℝ) < (((D.R : ℤ) * C.P.Kz + 1 : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_add, C.P.cast_RKz, Int.cast_one]
    exact h3
  have := Int.cast_lt.1 h4
  omega

theorem embed_mem_Act {x : κ₀ → ℤ} (hx : x ∈ C.c₀.verts) : embed 0 x ∈ C.P.Act := by
  refine C.P.mem_Act.2 ⟨(C.P.InB_embed_zero_iff x).2 ((C.P.spatialInBox_iff _).1 C.c₀_inBox x hx),
    _, D.ustar_mem_Zero, ?_⟩
  rw [Prod.dist_eq]
  apply max_lt
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt (C.c₀_near hx) C.P.one_div_K_lt_r
  · simp [C.P.hr]

theorem τ₀_zero : (0 : V) ∈ convexHull ℝ (C.y '' (C.τ₀ : Set (Option κ₀ → ℤ))) := by
  rw [τ₀, image_image_eq_range]
  apply C.stab₄
  intro x
  rw [y, C.P.y₀_embed_model x.1 (C.c₀_near' x.2), add_sub_cancel_left]
  exact C.η₄ _

theorem τ₀_nonempty : C.τ₀.Nonempty := by
  rw [← Finset.card_pos, τ₀, card_image_embed]
  omega

/-- The translates of `τ₀` are pairwise distinct. -/
theorem smul_τ₀_injective :
    Function.Injective (fun g : G => C.τ₀.image (fun x => g • x)) := by
  intro g h hgh
  simp only at hgh
  obtain ⟨x, hx⟩ := C.τ₀_nonempty
  have hgx : g • x ∈ C.τ₀.image (fun x => h • x) := by
    rw [← hgh]; exact Finset.mem_image_of_mem _ hx
  obtain ⟨x', hx', hhx'⟩ := Finset.mem_image.1 hgx
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨x₀', hx₀', rfl⟩ := Finset.mem_image.1 hx'
  have h1 : (h⁻¹ * g) • embed 0 x₀ = embed 0 x₀' := by
    rw [mul_smul, ← hhx', inv_smul_smul]
  have h2 : ∀ o, |embed 0 x₀ o - embed 0 x₀' o| ≤ 1 := by
    intro o
    cases o with
    | none => simp
    | some i => exact C.c₀.abs_sub_le_one hx₀ hx₀' i
  have := C.P.eq_one_of_near (C.embed_mem_Act hx₀) h2 h1
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- A time-`0` zero facet coming from a spatial cell of the box is a translate of `τ₀`. -/
theorem time0_zero_facet (C₁ : Cell κ₀) (hC₁ : C₁.InBox C.P.slo C.P.shi)
    (h0 : (0 : V) ∈ convexHull ℝ (C.y '' ((C₁.verts.image (embed 0) : Finset _) :
      Set (Option κ₀ → ℤ)))) :
    ∃ g : G, C₁.verts.image (embed 0) = C.τ₀.image (fun x => g • x) := by
  obtain ⟨⟨c, hc, hτc⟩, -⟩ := C.P.time0_boundary C₁ hC₁
  have hsmall : ∀ x₀ ∈ C₁.verts, ‖C.P.y₀ (embed 0 x₀)‖ < C.P.eps := fun x₀ hx₀ =>
    C.norm_y₀_lt_of_zero_mem hc hτc h0 (hτc (Finset.mem_image_of_mem _ hx₀))
  obtain ⟨x₁, hx₁⟩ : C₁.verts.Nonempty := by
    rw [← Finset.card_pos, C₁.card_verts]; omega
  have hb₁ : C.P.InB (embed 0 x₁) :=
    C.P.InB_of_mem_cells hc (hτc (Finset.mem_image_of_mem _ hx₁))
  obtain ⟨g, hg⟩ : ∃ g : G, ‖(C.P.pt (embed 0 x₁)).1 - g • D.ustar‖ < D.r₀ / 2 := by
    by_contra hcon
    push Not at hcon
    have := C.P.bot _ (C.P.pt_mem_Dom hb₁) (by simp) hcon
    exact absurd (hsmall x₁ hx₁) (not_lt.2 this)
  have hclose : ∀ x₀ ∈ C₁.verts,
      ‖(fun i => (x₀ i : ℝ) / C.P.K) - g • D.ustar‖ < D.r₀ := by
    intro x₀ hx₀
    have h1 : ‖(C.P.pt (embed 0 x₀)).1 - (C.P.pt (embed 0 x₁)).1‖ ≤ 1 / C.P.K :=
      C.P.norm_pt_fst_sub_le (fun o => by
        cases o with
        | none => simp
        | some i => exact C₁.abs_sub_le_one hx₀ hx₁ i)
    have := C.P.one_div_K_lt_r₀
    have := D.hr₀
    have h3 : ‖(fun i => (x₀ i : ℝ) / C.P.K) - g • D.ustar‖ ≤
        ‖(C.P.pt (embed 0 x₀)).1 - (C.P.pt (embed 0 x₁)).1‖ +
          ‖(C.P.pt (embed 0 x₁)).1 - g • D.ustar‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  obtain ⟨C₂, hC₂⟩ := C₁.exists_verts_eq_image_sperm (D.perm g⁻¹) (D.sgn g⁻¹)
  have himg : (C₁.verts.image (embed 0)).image (fun x => g⁻¹ • x) =
      C₂.verts.image (embed 0) := by
    rw [D.smul_image_embed, hC₂]
  have hC₂box : C₂.InBox C.P.slo C.P.shi := C.P.sperm_inBox hC₁ _ _ hC₂
  have h0' : (0 : V) ∈ convexHull ℝ (C.y '' ((C₂.verts.image (embed 0) : Finset _) :
      Set (Option κ₀ → ℤ))) := by
    rw [← himg]; exact C.zero_mem_smul g⁻¹ h0
  have hnear : ∀ x ∈ C₂.verts, ‖(fun i => (x i : ℝ) / C.P.K) - D.ustar‖ < D.r₀ := by
    intro x hx
    rw [hC₂] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
    rw [D.sperm_div, ← inv_smul_smul g D.ustar, D.norm_smul_sub]
    exact hclose x₀ hx₀
  by_cases hc₂ : C₂ = C.c₀
  · refine ⟨g, ?_⟩
    have hτ : C.τ₀ = (C₁.verts.image (embed 0)).image (fun x => g⁻¹ • x) := by
      rw [himg, hc₂]; rfl
    rw [hτ, Finset.image_image]
    conv_lhs => rw [← Finset.image_id (s := C₁.verts.image (embed 0))]
    congr 1
    funext x
    simp
  · exfalso
    refine C.stab₅ C₂ hC₂box hc₂ (fun x => C.y (embed 0 x.1)) (fun x => ?_) ?_
    · rw [y, C.P.y₀_embed_model x.1 (hnear x.1 x.2), add_sub_cancel_left]
      exact C.η₅ _
    · rw [← image_image_eq_range]
      exact h0'

open scoped Classical in
/-- The boundary zero facets, exactly as in the equivariant parity count. -/
noncomputable def BZ : Finset (Finset (Option κ₀ → ℤ)) :=
  (C.P.cells.biUnion (fun c => c.powersetCard (Fintype.card κ₀ + 1))).filter (fun τ =>
    (C.P.cells.filter (fun c => τ ⊆ c)).card = 1 ∧
      (0 : V) ∈ convexHull ℝ (C.y '' (τ : Set (Option κ₀ → ℤ))))

theorem mem_BZ {τ : Finset (Option κ₀ → ℤ)} :
    τ ∈ C.BZ ↔ (∃ c ∈ C.P.cells, τ ⊆ c ∧ τ.card = Fintype.card κ₀ + 1) ∧
      (C.P.cells.filter (fun c => τ ⊆ c)).card = 1 ∧
        (0 : V) ∈ convexHull ℝ (C.y '' (τ : Set (Option κ₀ → ℤ))) := by
  simp only [BZ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard]

theorem smul_τ₀_mem_BZ (g : G) : C.τ₀.image (fun x => g • x) ∈ C.BZ := by
  obtain ⟨C₃, hC₃⟩ := C.c₀.exists_verts_eq_image_sperm (D.perm g) (D.sgn g)
  have himg : C.τ₀.image (fun x => g • x) = C₃.verts.image (embed 0) := by
    rw [τ₀, D.smul_image_embed, hC₃]
  have hC₃box : C₃.InBox C.P.slo C.P.shi := C.P.sperm_inBox C.c₀_inBox _ _ hC₃
  obtain ⟨⟨c, hc, hsub⟩, h1⟩ := C.P.time0_boundary C₃ hC₃box
  refine C.mem_BZ.2 ⟨⟨c, hc, ?_, ?_⟩, ?_, C.zero_mem_smul g C.τ₀_zero⟩
  · rw [himg]; exact hsub
  · rw [himg]; exact card_image_embed C₃
  · rw [himg]; exact h1

theorem exists_of_mem_BZ {τ : Finset (Option κ₀ → ℤ)} (hτ : τ ∈ C.BZ) :
    ∃ g : G, τ = C.τ₀.image (fun x => g • x) := by
  obtain ⟨⟨c, hc, hτc, hτcard⟩, h1, h0⟩ := C.mem_BZ.1 hτ
  obtain ⟨Cc, hCbox, rfl⟩ := C.P.mem_cells.1 hc
  have hcardτ : τ.card = Fintype.card (Option κ₀) := by rw [Fintype.card_option]; exact hτcard
  obtain ⟨k, rfl⟩ := Cell.exists_facet_eq Cc τ hcardτ hτc
  obtain ⟨c', hne, hsub, -⟩ := Cell.exists_unique_neighbor Cc k
  have hc' : ¬ c'.InBox C.P.lo C.P.hi := by
    intro hc'
    have h2 : 1 < (C.P.cells.filter (fun c => Cc.facet k ⊆ c)).card := by
      refine Finset.one_lt_card.2 ⟨Cc.verts, ?_, c'.verts, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨hc, hτc⟩
      · exact Finset.mem_filter.2 ⟨C.P.verts_mem_cells hc', hsub⟩
      · intro heq; exact hne (Cell.verts_injective heq).symm
    omega
  obtain ⟨i, hi⟩ :=
    Cell.facet_subset_boundary_of_neighbor_not_inBox Cc c' k C.P.lo C.P.hi hCbox hne hsub hc'
  obtain ⟨x, hx⟩ : (Cc.facet k).Nonempty := by
    rw [← Finset.card_pos, hτcard]; omega
  have hxb : C.P.InB x := hCbox x (hτc hx)
  have hK := C.P.K_pos
  cases i with
  | none =>
    rcases hi with hlo | hhi
    · have hlo' : ∀ x ∈ Cc.facet k, x none = 2 * 0 := by
        intro x hx; rw [hlo x hx]; simp
      obtain ⟨C₁, hC₁⟩ := exists_cell_of_facet_in_slice Cc k 0 hlo'
      rw [mul_zero] at hC₁
      have hC₁box : C₁.InBox C.P.slo C.P.shi := by
        rw [C.P.spatialInBox_iff]
        intro x₀ hx₀
        have : embed 0 x₀ ∈ Cc.facet k := by rw [hC₁]; exact Finset.mem_image_of_mem _ hx₀
        exact (C.P.InB_embed_zero_iff x₀).1 (hCbox _ (hτc this))
      rw [hC₁] at h0 ⊢
      exact C.time0_zero_facet C₁ hC₁box h0
    · exfalso
      have hxt : x none = C.P.Kz := by rw [hhi x hx, Params.two_hi_none]
      refine C.zero_notMem_of_large hc (hτc hx) ?_ hτc h0
      apply C.P.top _ (C.P.pt_mem_Dom hxb)
      rw [Params.pt_snd, hxt, ← Params.K_eq]
      exact div_self (ne_of_gt hK)
  | some j =>
    exfalso
    have hxj : |x (some j)| = (D.R : ℤ) * C.P.Kz := by
      have hnn : (0 : ℤ) ≤ (D.R : ℤ) * C.P.Kz := by rw [Params.Kz]; positivity
      rcases hi with h | h
      · rw [h x hx, Params.two_lo_some, abs_neg, abs_of_nonneg hnn]
      · rw [h x hx, Params.two_hi_some, abs_of_nonneg hnn]
    refine C.zero_notMem_of_large hc (hτc hx) ?_ hτc h0
    apply C.P.side _ (C.P.pt_mem_Dom hxb) j
    rw [Params.pt_fst, abs_div, abs_of_pos hK, div_eq_iff (ne_of_gt hK), ← C.P.cast_RKz,
      ← hxj, Int.cast_abs]

theorem BZ_eq : C.BZ = Finset.univ.image (fun g : G => C.τ₀.image (fun x => g • x)) := by
  ext τ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hτ
    obtain ⟨g, rfl⟩ := C.exists_of_mem_BZ hτ
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact C.smul_τ₀_mem_BZ g

theorem card_BZ : C.BZ.card = Fintype.card G := by
  rw [BZ_eq, Finset.card_image_of_injective _ C.smul_τ₀_injective, Finset.card_univ]

include C in
/-- **The contradiction**: the parity count gives `2 |G| ∣ |G|`. -/
theorem false : False := by
  have hcount := two_mul_card_dvd_card_boundary_zero_facets D.ρ (Fintype.card κ₀) D.hV
    C.P.cells C.y (fun c hc => C.P.card_of_mem_cells hc)
    (fun g c hc => C.P.smul_mem_cells g hc) C.y_smul C.P.card_filter_le_two
    (fun c hc S hS hcard => C.hgen hc hS hcard)
    (fun c hc h g x hx hgx => C.hfree hc h g x hx hgx)
  have h2 : 2 * Fintype.card G ∣ C.BZ.card := hcount
  rw [C.card_BZ] at h2
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have := Nat.le_of_dvd hpos h2
  omega

end Config

end PuseyRudolph.Discrete
