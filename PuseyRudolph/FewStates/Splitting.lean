/-
Companion note `pusey-rudolph-few-states.tex`, Section 1: the splitting lemma.

The numerical range of an operator is convex (Toeplitz–Hausdorff), so a traceless operator has
an orthonormal basis in which its diagonal vanishes.
-/
import PuseyRudolph.Defs

open Matrix Module
open scoped ComplexOrder InnerProductSpace ComplexConjugate

namespace PuseyRudolph.FewStates

section NumericalRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma exists_phase (A B : ℂ) : ∃ u : ℂ, conj u * u = 1 ∧ (u * A + conj u * B).im = 0 := by
  by_cases hD : A - conj B = 0
  · refine ⟨1, by simp, ?_⟩
    have : A = conj B := sub_eq_zero.mp hD
    simp [this]
  · set D := A - conj B with hDdef
    have hn : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hD
    refine ⟨conj D / ‖D‖, ?_, ?_⟩
    · have h : conj D * D = (‖D‖ : ℂ) ^ 2 := by
        rw [mul_comm]; exact Complex.mul_conj' D
      simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      field_simp
      rw [mul_comm, h]
    · have h1 : (conj D / ‖D‖ * A + conj (conj D / ‖D‖) * B).im =
          (conj D / ‖D‖ * (A - conj B)).im := by
        simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal, mul_sub, Complex.add_im,
          Complex.sub_im]
        have : (conj D / ‖D‖ * conj B).im = -(D / ‖D‖ * B).im := by
          rw [← Complex.conj_im]
          simp
        rw [this]; ring
      rw [h1, ← hDdef, div_mul_eq_mul_div, mul_comm, Complex.mul_conj]
      rw [← Complex.ofReal_div, Complex.ofReal_im]

/-- The numerical range. -/
def numRange (T : E →ₗ[ℂ] E) : Set ℂ := {z | ∃ x : E, ‖x‖ = 1 ∧ ⟪x, T x⟫_ℂ = z}

/-- **Toeplitz–Hausdorff theorem.** -/
theorem convex_numRange (T : E →ₗ[ℂ] E) : Convex ℝ (numRange T) := by
  rintro α ⟨x, hx, hα⟩ β ⟨y, hy, hβ⟩ a b ha hb hab
  by_cases hαβ : α = β
  · subst hαβ
    refine ⟨x, hx, ?_⟩
    rw [hα, ← add_smul, hab, one_smul]
  have hδ : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hyy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  obtain ⟨u, hu, him⟩ := exists_phase ((⟪x, T y⟫_ℂ - α * ⟪x, y⟫_ℂ) / (β - α))
    ((⟪y, T x⟫_ℂ - α * ⟪y, x⟫_ℂ) / (β - α))
  set A := (⟪x, T y⟫_ℂ - α * ⟪x, y⟫_ℂ) / (β - α) with hA
  set B := (⟪y, T x⟫_ℂ - α * ⟪y, x⟫_ℂ) / (β - α) with hB
  set c : ℝ := (u * A + conj u * B).re with hc
  have hcc : u * A + conj u * B = (c : ℂ) := by
    apply Complex.ext <;> simp [hc, him]
  let z : ℝ → E := fun s => ((1 - s : ℝ) : ℂ) • x + ((s : ℂ) * u) • y
  have hzcont : Continuous z := by fun_prop
  -- the affinely normalised value of the form along the path
  have hval : ∀ s : ℝ, ⟪z s, T (z s)⟫_ℂ =
      α * ⟪z s, z s⟫_ℂ + (β - α) * ((s ^ 2 + s * (1 - s) * c : ℝ) : ℂ) := by
    intro s
    have h1 : ⟪x, T y⟫_ℂ = A * (β - α) + α * ⟪x, y⟫_ℂ := by rw [hA]; field_simp; ring
    have h2 : ⟪y, T x⟫_ℂ = B * (β - α) + α * ⟪y, x⟫_ℂ := by rw [hB]; field_simp; ring
    simp only [z, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hα, hβ, hxx, hyy, h1, h2, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← hcc]
    linear_combination ((s : ℂ) ^ 2 * β - α * (s : ℂ) ^ 2) * hu
  have hnn : ∀ s, ⟪z s, z s⟫_ℂ = ((‖z s‖ ^ 2 : ℝ) : ℂ) := by
    intro s; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  let F : ℝ → ℝ := fun s => s ^ 2 + s * (1 - s) * c - b * ‖z s‖ ^ 2
  have hF : ContinuousOn F (Set.Icc 0 1) := by
    apply Continuous.continuousOn; fun_prop
  have hz0 : z 0 = x := by simp [z]
  have hz1 : ‖z 1‖ = 1 := by
    have : ‖u‖ = 1 := by
      have h := congrArg norm hu
      rw [norm_mul, RCLike.norm_conj, norm_one] at h
      nlinarith [norm_nonneg u]
    simp [z, norm_smul, hy, this]
  have h0 : F 0 ≤ 0 := by simp [F, hz0, hx, hb]
  have h1 : 0 ≤ F 1 := by simp only [F, hz1]; nlinarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hF ⟨h0, h1⟩
  have hzs : z s ≠ 0 := by
    intro h
    have e1 := hval s
    have hPs : s ^ 2 + s * (1 - s) * c = 0 := by
      have := hs; simp only [F, h] at this; simpa using this
    -- `z s = 0` makes `x` a phase multiple of `y`, so the two values agree
    have hxy : ((1 - s : ℝ) : ℂ) • x = -(((s : ℂ) * u) • y) := eq_neg_of_add_eq_zero_left h
    have hq : ⟪((1 - s : ℝ) : ℂ) • x, T (((1 - s : ℝ) : ℂ) • x)⟫_ℂ =
        ⟪((s : ℂ) * u) • y, T (((s : ℂ) * u) • y)⟫_ℂ := by
      rw [hxy, map_neg, inner_neg_neg]
    have hq' : ⟪((1 - s : ℝ) : ℂ) • x, ((1 - s : ℝ) : ℂ) • x⟫_ℂ =
        ⟪((s : ℂ) * u) • y, ((s : ℂ) * u) • y⟫_ℂ := by rw [hxy, inner_neg_neg]
    simp only [map_smul, inner_smul_left, inner_smul_right, hα, hβ, hxx, hyy, map_mul,
      Complex.conj_ofReal] at hq hq'
    have e2 : ((1 - s : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
      linear_combination hq' + (s : ℂ) ^ 2 * hu
    have e3 : (s : ℂ) ^ 2 * (β - α) = 0 := by
      linear_combination -hq - (s : ℂ) ^ 2 * β * hu + α * e2
    have e4 : (s : ℂ) ^ 2 = 0 := (mul_eq_zero.mp e3).resolve_right hδ
    have e5 : s = 0 := by
      have : (s : ℂ) = 0 := by simpa using e4
      exact_mod_cast this
    rw [e5] at e2; simp at e2
  have hpos : 0 < ‖z s‖ := norm_pos_iff.mpr hzs
  have hne : ((‖z s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨((‖z s‖⁻¹ : ℝ) : ℂ) • z s, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · have hs' : s ^ 2 + s * (1 - s) * c = b * ‖z s‖ ^ 2 := by
      have := hs; simp only [F] at this; linarith
    rw [map_smul, inner_smul_left, inner_smul_right, hval, hnn, hs', Complex.conj_ofReal]
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]
    push_cast
    field_simp
    linear_combination (-α) * hab'

variable [FiniteDimensional ℂ E]

lemma exists_onb_of_orthonormal {n : ℕ} (hn : finrank ℂ E = n) {v : Fin n → E}
    (hv : Orthonormal ℂ v) : ∃ b : OrthonormalBasis (Fin n) ℂ E, ⇑b = v := by
  have h : Orthonormal ℂ (Set.univ.domRestrict v) := hv.comp _ Subtype.val_injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
  exact ⟨b, funext fun i => hb i (Set.mem_univ i)⟩

end NumericalRange

/-- A traceless operator has an orthonormal basis in which its diagonal vanishes. -/
theorem exists_onb_diag_zero (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E], finrank ℂ E = n → ∀ T : E →ₗ[ℂ] E,
    LinearMap.trace ℂ E T = 0 → ∃ b : OrthonormalBasis (Fin n) ℂ E, ∀ i, ⟪b i, T (b i)⟫_ℂ = 0 := by
  induction n with
  | zero =>
    intro E _ _ _ hn T _
    exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hn), fun i => i.elim0⟩
  | succ n ih =>
    intro E _ _ _ hn T hT
    have hfact : Fact (finrank ℂ E = n + 1) := ⟨hn⟩
    let b0 : OrthonormalBasis (Fin (n + 1)) ℂ E :=
      (stdOrthonormalBasis ℂ E).reindex (finCongr hn)
    -- zero is the mean of the diagonal, hence in the numerical range
    have h0 : (0 : ℂ) ∈ numRange T := by
      have hmem := (convex_numRange T).sum_mem (t := Finset.univ)
        (w := fun _ : Fin (n + 1) => (1 : ℝ) / (n + 1)) (z := fun i => ⟪b0 i, T (b0 i)⟫_ℂ)
        (fun _ _ => by positivity) (by simp; field_simp)
        (fun i _ => ⟨b0 i, b0.orthonormal.1 i, rfl⟩)
      rwa [← Finset.smul_sum, ← LinearMap.trace_eq_sum_inner, hT, smul_zero] at hmem
    obtain ⟨w, hw, hw0⟩ := h0
    have hwne : w ≠ 0 := by rintro rfl; simp at hw
    let K : Submodule ℂ E := (ℂ ∙ w)ᗮ
    have hK : finrank ℂ K = n := Submodule.finrank_orthogonal_span_singleton hwne
    let T' : K →ₗ[ℂ] K := (K.orthogonalProjectionOnto : E →ₗ[ℂ] K) ∘ₗ T ∘ₗ K.subtype
    have hT' : ∀ k : K, ⟪k, T' k⟫_ℂ = ⟪(k : E), T k⟫_ℂ := by
      intro k
      simp only [T', LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left k _
    -- glue `w` to an orthonormal basis of its complement
    have glue : ∀ c : OrthonormalBasis (Fin n) ℂ K, ∃ b : OrthonormalBasis (Fin (n + 1)) ℂ E,
        ⇑b = Fin.cons w (fun i => (c i : E)) := by
      intro c
      apply exists_onb_of_orthonormal hn
      have hperp : ∀ i, ⟪w, (c i : E)⟫_ℂ = 0 := fun i =>
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (c i).2
      have horth := c.orthonormal
      rw [orthonormal_iff_ite] at horth ⊢
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [inner_self_eq_norm_sq_to_K, hw]
      · simpa [(Fin.succ_ne_zero j).symm] using hperp j
      · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ite_false]
        rw [← inner_conj_symm, hperp i, map_zero]
      · simpa [Fin.succ_inj] using horth i j
    have htr' : LinearMap.trace ℂ K T' = 0 := by
      let c : OrthonormalBasis (Fin n) ℂ K := (stdOrthonormalBasis ℂ K).reindex (finCongr hK)
      obtain ⟨b, hb⟩ := glue c
      rw [LinearMap.trace_eq_sum_inner T' c]
      rw [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_succ, hb] at hT
      simpa [hw0, hT'] using hT
    obtain ⟨c, hc⟩ := ih K hK T' htr'
    obtain ⟨b, hb⟩ := glue c
    refine ⟨b, fun i => ?_⟩
    rw [hb]
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw0
    · simpa [hT'] using hc i

end PuseyRudolph.FewStates
