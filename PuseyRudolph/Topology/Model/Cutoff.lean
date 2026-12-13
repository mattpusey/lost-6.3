/-
The equivariant modified model map `Ψ`: equal to `Φ₀` away from the signed permutation matrices,
and exactly affine, `Ψ(1 + X) = L(X - Θ)`, near the identity.  Its zeros form the single free
orbit of `1 + Θ`.
-/
import PuseyRudolph.Topology.Model.Zeros

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-- A continuous cutoff, `1` on `[0, r/2]` and `0` on `[r, ∞)`. -/
noncomputable def cut (r t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t / r))

lemma continuous_cut (r : ℝ) : Continuous (cut r) := by
  unfold cut; fun_prop

lemma cut_nonneg (r t : ℝ) : 0 ≤ cut r t := le_max_left _ _

lemma cut_le_one (r t : ℝ) : cut r t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut_eq_one {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2) : cut r t = 1 := by
  have : 1 ≤ 2 - 2 * t / r := by
    rw [le_sub_comm, div_le_iff₀ hr]; linarith
  simp [cut, min_eq_left this]

lemma cut_eq_zero {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : cut r t = 0 := by
  have : 2 - 2 * t / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]; linarith
  simp [cut, min_le_of_right_le this]

lemma rho_mul_apply (g h : W d) (v : V d) : rho d (g * h) v = rho d g (rho d h v) := by
  rw [map_mul]; rfl

lemma rho_one_apply (v : V d) : rho d 1 v = v := by
  rw [map_one]; rfl

/-- The modified model map. -/
noncomputable def psi (r : ℝ) (Θ : Vec d) (u : Vec d) : V d :=
  phi0 u - ∑ g : W d, cut r ‖g • u - eye‖ • rho d g⁻¹ (Qv (g • u - eye) + L0 Θ)

lemma continuous_psi (r : ℝ) (Θ : Vec d) : Continuous (psi r Θ) := by
  unfold psi
  refine continuous_phi0.sub (continuous_finsetSum _ fun g _ => ?_)
  have h1 : Continuous fun u : Vec d => g • u - eye := (continuous_smulW g).sub continuous_const
  exact ((continuous_cut r).comp (continuous_norm.comp h1)).smul
    ((continuous_rho g⁻¹).comp ((continuous_Qv.comp h1).add continuous_const))

lemma psi_smul (r : ℝ) (Θ : Vec d) (h : W d) (u : Vec d) :
    psi r Θ (h • u) = rho d h (psi r Θ u) := by
  unfold psi
  rw [phi0_smul, map_sub, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  have e : h * (g * h)⁻¹ = g⁻¹ := by group
  simp only [Equiv.coe_mulRight, map_smul, mul_smul, ← rho_mul_apply, e]

lemma norm_smul_sub_eye_ge (g : W d) (hg : g ≠ 1) (u : Vec d) :
    1 - ‖u - eye‖ ≤ ‖g • u - eye‖ := by
  have h1 := one_le_norm_smul_eye_sub g hg
  have e : g • (eye : Vec d) - eye = (g • u - eye) - g • (u - eye) := by
    rw [smul_subW]; abel
  rw [e] at h1
  have h2 := norm_sub_le (g • u - eye) (g • (u - eye))
  rw [norm_smulW] at h2
  linarith

lemma psi_near (r : ℝ) (Θ : Vec d) (hr : 0 < r) (hr' : r ≤ 1 / 4) (u : Vec d)
    (hu : ‖u - eye‖ < r) :
    psi r Θ u = phi0 u - cut r ‖u - eye‖ • (Qv (u - eye) + L0 Θ) := by
  unfold psi
  rw [Finset.sum_eq_single (1 : W d)]
  · rw [one_smul, inv_one, rho_one_apply]
  · intro g _ hg
    rw [cut_eq_zero hr, zero_smul]
    linarith [norm_smul_sub_eye_ge g hg u]
  · simp

lemma psi_far (r : ℝ) (Θ : Vec d) (hr : 0 < r) (u : Vec d)
    (hu : ∀ g : W d, r ≤ ‖g • u - eye‖) : psi r Θ u = phi0 u := by
  unfold psi
  rw [Finset.sum_eq_zero, sub_zero]
  intro g _
  rw [cut_eq_zero hr (hu g), zero_smul]

lemma psi_model (r : ℝ) (Θ : Vec d) (hr : 0 < r) (hr' : r ≤ 1 / 4) (u : Vec d)
    (hu : ‖u - eye‖ ≤ r / 2) : psi r Θ u = L0 (u - eye - Θ) := by
  rw [psi_near r Θ hr hr' u (by linarith), cut_eq_one hr hu, one_smul]
  have : u = eye + (u - eye) := (add_sub_cancel eye u).symm
  conv_lhs => rw [this, phi0_eye_add]
  rw [map_sub L0 (u - eye) Θ]
  abel_nf

/-- Near the identity, the only zero of `Ψ` is `1 + Θ`. -/
lemma psi_eq_zero_near (r : ℝ) (Θ : Vec d) {K C : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKb : ∀ v : V d, ‖Leq.symm v‖ ≤ K * ‖v‖) (hCb : ∀ x : Vec d, ‖Qv x‖ ≤ C * ‖x‖ ^ 2)
    (hKC : K * C * r < 1 / 2) (hΘ : ‖Θ‖ < r / 4) (X : Vec d) (hX : ‖X‖ < r)
    (h : psi r Θ (eye + X) = 0) : X = Θ := by
  rw [psi_near r Θ hr hr' _ (by simpa using hX), add_sub_cancel_left, phi0_eye_add] at h
  have hL : ∀ z : Vec d, Leq.symm (L0 z) = z := fun z => Leq.symm_apply_apply z
  have h0 : X + Leq.symm (Qv X) - cut r ‖X‖ • (Leq.symm (Qv X) + Θ) = 0 := by
    have := congrArg Leq.symm h
    rw [map_sub, map_add, map_smul, map_add, hL, hL, map_zero] at this
    exact this
  have e : X = cut r ‖X‖ • Θ + (cut r ‖X‖ - 1) • Leq.symm (Qv X) := by
    linear_combination (norm := module) h0
  by_cases hβ1 : cut r ‖X‖ = 1
  · rw [hβ1, sub_self, zero_smul, add_zero, one_smul] at e
    exact e
  · exfalso
    have hXr : r / 2 < ‖X‖ := by
      by_contra h'
      exact hβ1 (cut_eq_one hr (not_lt.1 h'))
    have hβ0 := cut_nonneg r ‖X‖
    have hβ1' := cut_le_one r ‖X‖
    have h1 : ‖X‖ ≤ ‖Θ‖ + K * (C * ‖X‖ ^ 2) := by
      calc ‖X‖ = ‖cut r ‖X‖ • Θ + (cut r ‖X‖ - 1) • Leq.symm (Qv X)‖ := by rw [← e]
        _ ≤ ‖cut r ‖X‖ • Θ‖ + ‖(cut r ‖X‖ - 1) • Leq.symm (Qv X)‖ := norm_add_le _ _
        _ = |cut r ‖X‖| * ‖Θ‖ + |cut r ‖X‖ - 1| * ‖Leq.symm (Qv X)‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖Θ‖ + 1 * ‖Leq.symm (Qv X)‖ := by
              gcongr
              · rw [abs_of_nonneg hβ0]; exact hβ1'
              · rw [abs_of_nonpos (by linarith)]; linarith
        _ ≤ ‖Θ‖ + K * (C * ‖X‖ ^ 2) := by
              rw [one_mul, one_mul]
              gcongr
              exact (hKb _).trans (mul_le_mul_of_nonneg_left (hCb X) hK)
    have hX0 : 0 < ‖X‖ := by linarith
    have h2 : K * (C * ‖X‖ ^ 2) ≤ K * C * r * ‖X‖ := by
      have : K * (C * ‖X‖ ^ 2) = (K * C * ‖X‖) * ‖X‖ := by ring
      rw [this]
      gcongr
    have h3 : K * C * r * ‖X‖ < 1 / 2 * ‖X‖ := by gcongr
    linarith

/-- The zeros of `Ψ` form the orbit of `1 + Θ`. -/
lemma psi_eq_zero (r : ℝ) (Θ : Vec d) {K C : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKb : ∀ v : V d, ‖Leq.symm v‖ ≤ K * ‖v‖) (hCb : ∀ x : Vec d, ‖Qv x‖ ≤ C * ‖x‖ ^ 2)
    (hKC : K * C * r < 1 / 2) (hΘ : ‖Θ‖ < r / 4) (u : Vec d) (hu : psi r Θ u = 0) :
    ∃ g : W d, u = g • (eye + Θ) := by
  by_cases hfar : ∀ g : W d, r ≤ ‖g • u - eye‖
  · rw [psi_far r Θ hr u hfar] at hu
    obtain ⟨g, hg⟩ := exists_smul_eq_eye_of_phi0_eq_zero u hu
    have := hfar g
    rw [hg, sub_self, norm_zero] at this
    linarith
  · obtain ⟨g, hg⟩ : ∃ g : W d, ‖g • u - eye‖ < r := by
      by_contra hcon
      exact hfar fun g => not_lt.1 fun h => hcon ⟨g, h⟩
    have hpsiN : psi r Θ (eye + (g • u - eye)) = 0 := by
      rw [add_sub_cancel, psi_smul, hu, map_zero]
    have hX := psi_eq_zero_near r Θ hr hr' hK hC hKb hCb hKC hΘ _ hg hpsiN
    refine ⟨g⁻¹, ?_⟩
    rw [← hX, add_sub_cancel, inv_smul_smul]

end PuseyRudolph.Model
