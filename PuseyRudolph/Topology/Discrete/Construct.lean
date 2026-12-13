/-
Construction of a `Config` for the discrete degree argument: the compactness margins, the mesh,
the spatial cell of the model zero with its stability margins, and the generic equivariant
perturbation.
-/
import PuseyRudolph.Topology.Discrete.Lattice

set_option linter.unusedSectionVars false

namespace PuseyRudolph.Discrete

open JOne DiscreteAux

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]
  {G : Type*} [Group G] [Fintype G] [MulAction G (κ₀ → ℝ)] [MulAction G (Option κ₀ → ℤ)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Data

variable (D : Data κ₀ G V)

/-- The free margin: `G` moves the spatial part of every zero by at least `r₁`. -/
theorem exists_free_margin : ∃ r₁ > 0, ∀ g : G, ∀ p ∈ D.Dom, D.F p = 0 → g ≠ 1 →
    r₁ ≤ ‖g • p.1 - p.1‖ := by
  apply exists_pos_forall_of_finite
    (P := fun g c => ∀ p ∈ D.Dom, D.F p = 0 → g ≠ 1 → c ≤ ‖g • p.1 - p.1‖)
  · intro g c c' _ hc'c h p hp h0 hg
    exact hc'c.trans (h p hp h0 hg)
  · intro g
    by_cases hg : g = 1
    · exact ⟨1, one_pos, fun p _ _ h => absurd hg h⟩
    · have hZc : IsCompact (D.Dom ∩ D.F ⁻¹' {0}) :=
        D.isCompact_Dom.of_isClosed_subset
          (D.continuousOn_F.preimage_isClosed_of_isClosed D.isCompact_Dom.isClosed
            isClosed_singleton) Set.inter_subset_left
      have hcont : ContinuousOn (fun p : (κ₀ → ℝ) × ℝ => ‖g • p.1 - p.1‖)
          (D.Dom ∩ D.F ⁻¹' {0}) :=
        (((D.continuous_smul g).comp continuous_fst).sub continuous_fst).norm.continuousOn
      obtain ⟨c, hc, hle⟩ := exists_pos_le_of_isCompact hZc hcont (by
        rintro p ⟨hp, h0⟩
        apply norm_pos_iff.2
        intro h
        apply hg
        exact D.hfree p.1 p.2 hp.1 hp.2 h0 g (sub_eq_zero.1 h))
      exact ⟨c, hc, fun p hp h0 _ => hle p ⟨hp, h0⟩⟩

/-- Existence of margins and mesh. -/
theorem exists_params : Nonempty (Params D) := by
  have hD := D.isCompact_Dom
  have hF := D.continuousOn_F
  obtain ⟨r₁, hr₁, hfree⟩ := D.exists_free_margin
  have hr : 0 < r₁ / 4 := by positivity
  let Cset : Set ((κ₀ → ℝ) × ℝ) := D.Dom ∩
    ({p | ∀ z ∈ D.Zero, r₁ / 4 ≤ dist p z} ∪ {p | ∃ i, |p.1 i| = D.R} ∪ {p | p.2 = 1} ∪
      {p | p.2 = 0 ∧ ∀ g : G, D.r₀ / 2 ≤ ‖p.1 - g • D.ustar‖})
  have hc1 : IsClosed {p : (κ₀ → ℝ) × ℝ | ∀ z ∈ D.Zero, r₁ / 4 ≤ dist p z} := by
    have : {p : (κ₀ → ℝ) × ℝ | ∀ z ∈ D.Zero, r₁ / 4 ≤ dist p z} =
        ⋂ z ∈ D.Zero, {p | r₁ / 4 ≤ dist p z} := by
      ext p; simp
    rw [this]
    exact isClosed_biInter fun z _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hc2 : IsClosed {p : (κ₀ → ℝ) × ℝ | ∃ i, |p.1 i| = D.R} := by
    have : {p : (κ₀ → ℝ) × ℝ | ∃ i, |p.1 i| = D.R} =
        ⋃ i, {p : (κ₀ → ℝ) × ℝ | |p.1 i| = (D.R : ℝ)} := by
      ext p; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq (continuous_abs.comp ((continuous_apply i).comp continuous_fst))
        continuous_const
  have hc3 : IsClosed {p : (κ₀ → ℝ) × ℝ | p.2 = 1} := isClosed_eq continuous_snd continuous_const
  have hc4 : IsClosed {p : (κ₀ → ℝ) × ℝ | p.2 = 0 ∧ ∀ g : G, D.r₀ / 2 ≤ ‖p.1 - g • D.ustar‖} := by
    have : {p : (κ₀ → ℝ) × ℝ | p.2 = 0 ∧ ∀ g : G, D.r₀ / 2 ≤ ‖p.1 - g • D.ustar‖} =
        {p | p.2 = 0} ∩ ⋂ g : G, {p | D.r₀ / 2 ≤ ‖p.1 - g • D.ustar‖} := by
      ext p; simp
    rw [this]
    exact (isClosed_eq continuous_snd continuous_const).inter (isClosed_iInter fun g =>
      isClosed_le continuous_const ((continuous_fst.sub continuous_const).norm))
  have hCclosed : IsClosed Cset :=
    hD.isClosed.inter (((hc1.union hc2).union hc3).union hc4)
  obtain ⟨eps, heps, hle⟩ := exists_pos_le_norm hD hF hCclosed Set.inter_subset_left (by
    rintro p ⟨hp, ((h | ⟨i, hi⟩) | h) | ⟨h, hg⟩⟩ h0
    · have := h p ⟨hp, h0⟩
      rw [dist_self] at this
      linarith
    · have := D.hbdry p.1 p.2 hp.1 hp.2 h0 i
      rw [hi] at this
      exact lt_irrefl _ this
    · apply D.htop p.1 hp.1
      rw [← h]; exact h0
    · obtain ⟨g, hg'⟩ := D.hzero p.1 hp.1 (by rw [← h]; exact h0)
      have := hg g
      rw [hg', sub_self, norm_zero] at this
      linarith [D.hr₀])
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hD.uniformContinuousOn_of_continuous hF) (eps / 4) (by positivity)
  have hmin : 0 < min δ (min (r₁ / 4) (D.r₀ / 4)) := by
    have := D.hr₀
    positivity
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hmin (show (1 / 2 : ℝ) < 1 by norm_num)
  have hpow : 1 / (2 : ℝ) ^ (a + 1) ≤ (1 / 2 : ℝ) ^ a := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ a)
  have hKa := lt_of_le_of_lt hpow ha
  rw [lt_min_iff, lt_min_iff] at hKa
  exact ⟨{
    r₁ := r₁
    r := r₁ / 4
    eps := eps
    δ := δ
    a := a
    hr₁ := hr₁
    hr := hr
    hrr₁ := by linarith
    heps := heps
    hδ := hδ
    free := fun p hp h0 g hg => hfree g p hp h0 hg
    far := fun p hp h => hle p ⟨hp, Or.inl (Or.inl (Or.inl h))⟩
    side := fun p hp i hi => hle p ⟨hp, Or.inl (Or.inl (Or.inr ⟨i, hi⟩))⟩
    top := fun p hp h => hle p ⟨hp, Or.inl (Or.inr h)⟩
    bot := fun p hp h hg => hle p ⟨hp, Or.inr ⟨h, hg⟩⟩
    unif := fun p hp q hq h => hunif p hp q hq h
    hKδ := hKa.1
    hKr := hKa.2.1
    hKr₀ := hKa.2.2 }⟩

end Data

namespace Params

variable {D : Data κ₀ G V} (P : Params D)

include P in
/-- Existence of a complete configuration. -/
theorem exists_config : Nonempty (Config D) := by
  have hK := P.K_pos
  have hKne : (1 / P.K) ≠ 0 := one_div_ne_zero (ne_of_gt hK)
  obtain ⟨c₀, hint, huniq⟩ := exists_unique_cell_of_generic _ (D.hgen (P.a + 1))
  have hp₀K : (fun i => (2 : ℝ) ^ (P.a + 1) * D.ustar i) = P.K • D.ustar := by
    funext i; simp [Params.K]
  rw [hp₀K] at hint huniq
  -- the vertices of `c₀` are within distance `1` of `K • ustar`
  have hc₀ : ∀ x ∈ c₀.verts, ∀ i, |(x i : ℝ) - P.K * D.ustar i| ≤ 1 := by
    intro x hx i
    have hsub : c₀.hull ⊆ Metric.closedBall (fun j => (x j : ℝ)) 1 := by
      apply convexHull_min _ (convex_closedBall _ _)
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro j
      rw [Real.dist_eq]
      show |(w j : ℝ) - x j| ≤ 1
      exact_mod_cast c₀.abs_sub_le_one hw hx j
    have h1 := hsub (interior_subset hint)
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one] at h1
    have h2 := h1 i
    rw [Real.dist_eq, abs_sub_comm] at h2
    simpa using h2
  -- the model labels
  let lab : (κ₀ → ℤ) → V := fun x => D.L (fun i => (x i : ℝ) / P.K - D.ustar i)
  have hlab : ∀ x : κ₀ → ℤ, lab x = D.L ((1 / P.K) • (fun i => (x i : ℝ)) - D.ustar) := by
    intro x
    simp only [lab]
    congr 1
    funext i
    simp [div_eq_inv_mul]
  have hrange : ∀ c : Cell κ₀, Set.range (fun x : c.verts => lab x.1) =
      (fun w => D.L ((1 / P.K) • w - D.ustar)) ''
        ((fun (x : κ₀ → ℤ) (i : κ₀) => (x i : ℝ)) '' (c.verts : Set (κ₀ → ℤ))) := by
    intro c
    rw [Set.image_image]
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists, hlab, exists_prop]
  have hzeroK : D.L ((1 / P.K) • (P.K • D.ustar) - D.ustar) = 0 := by
    rw [smul_smul, one_div_mul_cancel (ne_of_gt hK), one_smul, sub_self, map_zero]
  -- stability at `c₀`
  have hint0 : (0 : V) ∈ interior (convexHull ℝ (Set.range (fun x : c₀.verts => lab x.1))) := by
    rw [hrange]
    exact zero_mem_interior_convexHull_image D.L hKne D.ustar hint hzeroK
  obtain ⟨ε₄, hε₄, hstab₄⟩ :=
    exists_pos_forall_zero_mem_convexHull (fun x : c₀.verts => lab x.1) hint0
  -- stability at the other cells of the spatial box
  have hfin : {c' : Cell κ₀ | c'.InBox P.slo P.shi ∧ c' ≠ c₀}.Finite :=
    (Cell.finite_inBox P.slo P.shi).subset (fun c h => h.1)
  have := hfin.to_subtype
  obtain ⟨ε₅, hε₅, hstab₅⟩ := exists_pos_forall_of_finite
    (ι := {c' : Cell κ₀ | c'.InBox P.slo P.shi ∧ c' ≠ c₀})
    (P := fun c' e => ∀ y' : (c' : Cell κ₀).verts → V,
      (∀ x, ‖y' x - lab x.1‖ < e) → (0 : V) ∉ convexHull ℝ (Set.range y'))
    (fun i c c' _ hle h y' hy' => h y' (fun x => lt_of_lt_of_le (hy' x) hle))
    (fun c' => by
      apply exists_pos_forall_zero_notMem_convexHull (fun x : (c' : Cell κ₀).verts => lab x.1)
      rw [hrange]
      intro h0
      have := mem_convexHull_of_zero_mem_image D.L hKne D.ustar hzeroK h0
      exact c'.2.2 (huniq c'.1 this))
  -- the generic perturbation
  have hsub : ∀ S ∈ P.Ssets, S ⊆ P.Act := by
    intro S hS
    obtain ⟨c, -, hcA, hSc, -⟩ := P.mem_Ssets.1 hS
    exact hSc.trans hcA
  have hcard : ∀ S ∈ P.Ssets, S.card ≤ Module.finrank ℝ V := by
    intro S hS
    obtain ⟨c, -, -, -, h⟩ := P.mem_Ssets.1 hS
    rw [D.hV]; exact h
  have horb : ∀ S ∈ P.Ssets, ∀ x ∈ S, ∀ x' ∈ S, ∀ g : G, g • x = x' → x = x' := by
    intro S hS x hx x' hx' g hg
    obtain ⟨c, hc, hcA, hSc, -⟩ := P.mem_Ssets.1 hS
    have := P.eq_one_of_near (hcA (hSc hx))
      (P.abs_sub_le_one_of_mem_cells hc (hSc hx) (hSc hx')) hg
    rw [← hg, this, one_smul]
  have hbound : 0 < min (P.eps / 4) (min (ε₄ / 2) (ε₅ / 2)) := by
    have := P.heps
    positivity
  obtain ⟨η, hηeq, hηle, -, hηlin⟩ := exists_equivariant_perturbation D.ρ P.y₀ P.y₀_smul P.Act
    (fun g x hx => P.smul_mem_Act g hx) (fun g x hx h => P.eq_one_of_mem_Act hx h) P.Ssets hsub
    hcard horb _ hbound
  exact ⟨{
    P := P
    c₀ := c₀
    hc₀ := hc₀
    ε₄ := ε₄
    ε₅ := ε₅
    hε₄ := hε₄
    hε₅ := hε₅
    stab₄ := fun y' hy' => hstab₄ y' hy'
    stab₅ := fun c' hc' hne y' hy' => hstab₅ ⟨c', hc', hne⟩ y' hy'
    η := η
    η_equiv := hηeq
    η_eps := fun x => (hηle x).trans (min_le_left _ _)
    η₄ := fun x => lt_of_le_of_lt ((hηle x).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith)
    η₅ := fun x => lt_of_le_of_lt ((hηle x).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by linarith)
    η_lin := hηlin }⟩

end Params

end PuseyRudolph.Discrete
