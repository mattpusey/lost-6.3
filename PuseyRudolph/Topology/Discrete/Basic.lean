/-
General auxiliary lemmas for the discrete degree argument: positive margins from compactness,
finite minima of margins, and convex hulls under affine isomorphisms.
-/
import Mathlib

namespace PuseyRudolph.DiscreteAux

/-- A continuous positive function on a compact set has a positive lower bound. -/
theorem exists_pos_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- A function continuous on a compact set `D` and nonvanishing on a closed subset `C ⊆ D` is
bounded away from zero on `C`. -/
theorem exists_pos_le_norm {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
    {D C : Set X} (hD : IsCompact D) {F : X → E} (hF : ContinuousOn F D) (hC : IsClosed C)
    (hCD : C ⊆ D) (hne : ∀ p ∈ C, F p ≠ 0) : ∃ c > 0, ∀ p ∈ C, c ≤ ‖F p‖ :=
  exists_pos_le_of_isCompact (hD.of_isClosed_subset hC hCD) ((hF.mono hCD).norm)
    (fun p hp => norm_pos_iff.2 (hne p hp))

/-- Finitely many positive margins (each of which may be decreased) have a common value. -/
theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i c c', 0 < c' → c' ≤ c → P i c → P i c') (h : ∀ i, ∃ c > 0, P i c) :
    ∃ c > 0, ∀ i, P i c := by
  choose c hc hP using h
  cases nonempty_fintype ι
  have hne : (insert 1 (Finset.univ.image c)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 (Finset.univ.image c)).min' hne, ?_, fun i => hmono i (c i) _ ?_ ?_ (hP i)⟩
  · obtain h | h := Finset.mem_insert.1 (Finset.min'_mem _ hne)
    · rw [h]; exact one_pos
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      rw [← hi]; exact hc i
  · obtain h | h := Finset.mem_insert.1 (Finset.min'_mem _ hne)
    · rw [h]; exact one_pos
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      rw [← hi]; exact hc i
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c
      (Finset.mem_univ i)))

/-- If all points of `S` are closer to `v` than `‖v‖`, the origin is not in the convex hull. -/
theorem zero_notMem_convexHull_of_forall_norm_sub_lt {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {v : V} {ρ : ℝ} (hS : ∀ w ∈ S, ‖w - v‖ < ρ) (hv : ρ ≤ ‖v‖) :
    (0 : V) ∉ convexHull ℝ S := by
  intro h0
  have hsub : convexHull ℝ S ⊆ Metric.ball v ρ :=
    convexHull_min (fun w hw => by rw [mem_ball_iff_norm]; exact hS w hw) (convex_ball v ρ)
  have := hsub h0
  rw [mem_ball_iff_norm, zero_sub, norm_neg] at this
  linarith

section Affine

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine map `w ↦ L (c • w - b)` as an `AffineMap`. -/
def affL (L : E ≃ₗ[ℝ] V) (c : ℝ) (b : E) : E →ᵃ[ℝ] V where
  toFun w := L (c • w - b)
  linear := c • L.toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, smul_add, LinearMap.smul_apply, LinearEquiv.coe_coe]
    rw [add_sub_assoc, map_add, map_smul]

theorem affL_apply (L : E ≃ₗ[ℝ] V) (c : ℝ) (b : E) (w : E) : affL L c b w = L (c • w - b) := rfl

theorem image_convexHull_affL (L : E ≃ₗ[ℝ] V) (c : ℝ) (b : E) (S : Set E) :
    (fun w => L (c • w - b)) '' convexHull ℝ S =
      convexHull ℝ ((fun w => L (c • w - b)) '' S) :=
  (affL L c b).image_convexHull S

/-- If `p` is an interior point of the convex hull of `S` and the affine isomorphism
`w ↦ L (c • w - b)` maps `p` to `0`, then `0` is an interior point of the convex hull of the
image of `S`. -/
theorem zero_mem_interior_convexHull_image [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0) (b : E)
    {S : Set E} {p : E} (hp : p ∈ interior (convexHull ℝ S)) (hp0 : L (c • p - b) = 0) :
    (0 : V) ∈ interior (convexHull ℝ ((fun w => L (c • w - b)) '' S)) := by
  let h : E ≃ₜ V := (Homeomorph.smulOfNeZero c hc).trans
    ((Homeomorph.subRight b).trans L.toContinuousLinearEquiv.toHomeomorph)
  have hh : ∀ w, h w = L (c • w - b) := fun w => rfl
  have hfun : (fun w => L (c • w - b)) = ⇑h := funext fun w => (hh w).symm
  rw [← image_convexHull_affL, hfun, ← Homeomorph.image_interior]
  exact ⟨p, hp, by rw [hh, hp0]⟩

/-- If `0` is in the convex hull of the image of `S` under the affine isomorphism
`w ↦ L (c • w - b)`, and this map sends `p` to `0`, then `p` is in the convex hull of `S`. -/
theorem mem_convexHull_of_zero_mem_image (L : E ≃ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0) (b : E)
    {S : Set E} {p : E} (hp0 : L (c • p - b) = 0)
    (h0 : (0 : V) ∈ convexHull ℝ ((fun w => L (c • w - b)) '' S)) :
    p ∈ convexHull ℝ S := by
  rw [← image_convexHull_affL] at h0
  obtain ⟨w, hw, hw0⟩ := h0
  have : w = p := by
    have h1 : L (c • w - b) = L (c • p - b) := by rw [hp0]; exact hw0
    have h2 : c • w = c • p := by simpa using L.injective h1
    exact smul_right_injective E hc h2
  rw [← this]; exact hw

end Affine

end PuseyRudolph.DiscreteAux
