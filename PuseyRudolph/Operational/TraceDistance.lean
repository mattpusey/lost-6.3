/-
Part B of the operational consequence (page 1 "Consequence" and the last paragraph of page 3
of `pusey-rudolph-proof.tex`): the trace distance of general (mixed) states.
-/
import PuseyRudolph.Operational

/-!
# Trace distance and the operational consequence for mixed-state ensembles

* `traceDist ρ σ` is defined variationally (Helstrom form): the supremum, over all effects
  `0 ≤ E ≤ 1`, of `Re tr(E (ρ - σ))`. `traceDist_eq_half_sum_abs_eigenvalues` shows that it equals
  `½ ∑ₖ |λₖ(ρ - σ)|` (i.e. `½‖ρ - σ‖₁`) whenever `ρ - σ` is Hermitian and `tr ρ = tr σ`.
* `traceDist_pure`: `D(ψψ^*, φφ^*) = √(1 - |ψ^*φ|^2) = pureTraceDist ψ φ` for unit vectors.
* `traceDist_sum_le`, `traceDist_sum_sum_le`: joint convexity of the trace distance.
* `avgTraceDist_le`: `Δ ≤ √(1 - tr(ρσ))` for arbitrary finite mixed-state ensembles
  (spectral refinement into pure states, convexity, and the Jensen bound of
  `PuseyRudolph.Operational`).
* `isGreatest_avgTraceDistValues`: given an unbiased pair, `max Δ = √(1 - tr(ρσ))`, attained by
  pure-state ensembles.
* `optSuccessProb_eq` (Helstrom): the optimal equal-prior two-outcome success probability is
  `(1 + D)/2`; `isGreatest_avgOptSuccessValues`: `P_opt = (1 + √(1 - tr(ρσ)))/2`.
-/

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-! ### Effects and the variational trace distance -/

/-- An *effect* (two-outcome POVM element): `0 ≤ E ≤ 1`. -/
def IsEffect (E : Matrix (Fin d) (Fin d) ℂ) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

/-- The set of values `Re tr(E (ρ - σ))` over effects `E`. -/
def effectValues (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  {r | ∃ E, IsEffect E ∧ (E * (ρ - σ)).trace.re = r}

/-- The trace distance, in its variational (Helstrom) form:
`D(ρ, σ) = sup {Re tr(E (ρ - σ)) | 0 ≤ E ≤ 1}`. -/
noncomputable def traceDist (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ := sSup (effectValues ρ σ)

lemma IsEffect.zero : IsEffect (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩

lemma IsEffect.one_sub {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsEffect E) : IsEffect (1 - E) :=
  ⟨hE.2, by simpa using hE.1⟩

lemma IsEffect.diag_le_one {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsEffect E) (i : Fin d) :
    (E i i).re ≤ 1 := by
  have := hE.2.diag_nonneg (i := i)
  rw [Matrix.sub_apply, one_apply_eq] at this
  have := (Complex.nonneg_iff.1 this).1
  simp at this
  linarith

lemma IsEffect.normSq_apply_le_one {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsEffect E)
    (i j : Fin d) : Complex.normSq (E i j) ≤ 1 := by
  set e := E i j with he
  set x : Fin d → ℂ := Pi.single i 1 - (starRingEnd ℂ e) • Pi.single j 1 with hx
  have h0 := hE.1.re_dotProduct_nonneg x
  have hji : E j i = starRingEnd ℂ e := by
    rw [he]; exact (hE.1.isHermitian.apply j i).symm
  have hq : star x ⬝ᵥ (E *ᵥ x) = E i i - 2 * (Complex.normSq e : ℂ) +
      (Complex.normSq e : ℂ) * E j j := by
    simp only [hx, star_sub, star_smul, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, Pi.star_single, star_one, mulVec_single_one,
      single_dotProduct, smul_eq_mul, one_mul, col_apply, hji, ← he]
    simp only [RCLike.star_def, Complex.conj_conj, ← Complex.mul_conj]
    ring
  rw [hq] at h0
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im] at h0
  have hii := hE.diag_le_one i
  have hjj := hE.diag_le_one j
  have hjj0 : 0 ≤ (E j j).re := (Complex.nonneg_iff.1 (hE.1.diag_nonneg (i := j))).1
  have hn := Complex.normSq_nonneg e
  norm_num at h0
  nlinarith

/-- Effects have entries of modulus at most `1`, so `Re tr(E M)` is bounded. -/
lemma IsEffect.re_trace_mul_le {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsEffect E)
    (M : Matrix (Fin d) (Fin d) ℂ) : (E * M).trace.re ≤ ∑ i, ∑ j, ‖M j i‖ := by
  rw [trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  have h1 : ‖E i j‖ ≤ 1 := by
    have := hE.normSq_apply_le_one i j
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (E i j)]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1)

lemma bddAbove_effectValues (ρ σ : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove (effectValues ρ σ) := by
  refine ⟨∑ i, ∑ j, ‖(ρ - σ) j i‖, ?_⟩
  rintro r ⟨E, hE, rfl⟩
  exact hE.re_trace_mul_le _

lemma effectValues_nonempty (ρ σ : Matrix (Fin d) (Fin d) ℂ) :
    (effectValues ρ σ).Nonempty := ⟨_, 0, IsEffect.zero, rfl⟩

lemma le_traceDist {ρ σ E : Matrix (Fin d) (Fin d) ℂ} (hE : IsEffect E) :
    (E * (ρ - σ)).trace.re ≤ traceDist ρ σ :=
  le_csSup (bddAbove_effectValues ρ σ) ⟨E, hE, rfl⟩

lemma traceDist_le {ρ σ : Matrix (Fin d) (Fin d) ℂ} {c : ℝ}
    (h : ∀ E, IsEffect E → (E * (ρ - σ)).trace.re ≤ c) : traceDist ρ σ ≤ c :=
  csSup_le (effectValues_nonempty ρ σ) (by rintro r ⟨E, hE, rfl⟩; exact h E hE)

lemma traceDist_nonneg (ρ σ : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ traceDist ρ σ := by
  simpa using le_traceDist (ρ := ρ) (σ := σ) IsEffect.zero

lemma traceDist_self (ρ : Matrix (Fin d) (Fin d) ℂ) : traceDist ρ ρ = 0 :=
  le_antisymm (traceDist_le fun E _ => by simp) (traceDist_nonneg ρ ρ)

/-! ### Joint convexity -/

/-- **Convexity of the trace distance** (jointly, with a common family of nonnegative
weights). -/
theorem traceDist_sum_le {α : Type*} (s : Finset α) (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (X Y : α → Matrix (Fin d) (Fin d) ℂ) :
    traceDist (∑ a ∈ s, (w a : ℂ) • X a) (∑ a ∈ s, (w a : ℂ) • Y a) ≤
      ∑ a ∈ s, w a * traceDist (X a) (Y a) := by
  refine traceDist_le fun E hE => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← smul_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (le_traceDist hE) (hw a ha)

/-- **Joint convexity**, double-sum form: if `ρ' = ∑ₐ rₐ Xₐ` and `σ' = ∑_b s_b Y_b` with
probability weights, then `D(ρ', σ') ≤ ∑ₐ ∑_b rₐ s_b D(Xₐ, Y_b)`. -/
theorem traceDist_sum_sum_le {α β : Type*} [Fintype α] [Fintype β] (r : α → ℝ) (s : β → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (hr1 : ∑ a, r a = 1) (hs1 : ∑ b, s b = 1)
    (X : α → Matrix (Fin d) (Fin d) ℂ) (Y : β → Matrix (Fin d) (Fin d) ℂ) :
    traceDist (∑ a, (r a : ℂ) • X a) (∑ b, (s b : ℂ) • Y b) ≤
      ∑ a, ∑ b, r a * s b * traceDist (X a) (Y b) := by
  have hX : ∑ a, (r a : ℂ) • X a = ∑ x : α × β, ((r x.1 * s x.2 : ℝ) : ℂ) • X x.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Complex.ofReal_mul, mul_smul]
    rw [← Finset.smul_sum, ← Finset.sum_smul]
    simp only [← Complex.ofReal_sum, hs1, Complex.ofReal_one, one_smul]
  have hY : ∑ b, (s b : ℂ) • Y b = ∑ x : α × β, ((r x.1 * s x.2 : ℝ) : ℂ) • Y x.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Complex.ofReal_mul, mul_comm (r _ : ℂ), mul_smul]
    rw [← Finset.smul_sum, ← Finset.sum_smul]
    simp only [← Complex.ofReal_sum, hr1, Complex.ofReal_one, one_smul]
  rw [hX, hY]
  refine (traceDist_sum_le Finset.univ (fun x : α × β => r x.1 * s x.2)
    (fun x _ => mul_nonneg (hr x.1) (hs x.2)) (fun x => X x.1) (fun x => Y x.2)).trans_eq ?_
  rw [Fintype.sum_prod_type]

/-! ### The pure-state formula -/

/-- `tr(E vv^*) = v^* E v`. -/
lemma trace_mul_pure (E : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (E * vecMulVec v (star v)).trace = star v ⬝ᵥ (E *ᵥ v) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- The rank-one projection onto a unit vector is an effect. -/
lemma isEffect_pure {u : Fin d → ℂ} (hu : star u ⬝ᵥ u = 1) :
    IsEffect (vecMulVec u (star u)) := by
  refine ⟨posSemidef_vecMulVec_self_star u, ?_⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact isHermitian_one.sub (posSemidef_vecMulVec_self_star u).isHermitian
  · have h := (Matrix.PosDef.one (n := Fin d) (R := ℂ)).star_dotProduct_mulVec_mul_le u x
    simp only [one_mulVec, hu, one_mul] at h
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_dotProduct x u, mul_comm]
    exact sub_nonneg.2 h

/-- The algebraic identity behind the spectral decomposition of `ψψ^* - φφ^*`:
with `a = cψ - z̄φ` and `b = cφ - zψ` (`c` real), `aa^* - bb^* = (c^2 - |z|^2)(ψψ^* - φφ^*)`. -/
lemma pure_sub_pure_identity (ψ φ : Fin d → ℂ) (c : ℝ) (z : ℂ) :
    vecMulVec ((c : ℂ) • ψ - starRingEnd ℂ z • φ) (star ((c : ℂ) • ψ - starRingEnd ℂ z • φ)) -
      vecMulVec ((c : ℂ) • φ - z • ψ) (star ((c : ℂ) • φ - z • ψ)) =
      ((c : ℂ) ^ 2 - z * starRingEnd ℂ z) •
        (vecMulVec ψ (star ψ) - vecMulVec φ (star φ)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.star_apply, star_sub, star_smul, smul_eq_mul, RCLike.star_def, Complex.conj_conj,
    Complex.conj_ofReal]
  ring

/-- Expansion of `(αψ + βφ)^* (γψ + δφ)`. -/
lemma dotProduct_lincomb (ψ φ : Fin d → ℂ) (α β γ δ : ℂ) :
    star (α • ψ + β • φ) ⬝ᵥ (γ • ψ + δ • φ) =
      starRingEnd ℂ α * γ * (star ψ ⬝ᵥ ψ) + starRingEnd ℂ α * δ * (star ψ ⬝ᵥ φ) +
      starRingEnd ℂ β * γ * (star φ ⬝ᵥ ψ) + starRingEnd ℂ β * δ * (star φ ⬝ᵥ φ) := by
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, RCLike.star_def]
  ring

/-- **Pure-state formula**: `D(ψψ^*, φφ^*) = √(1 - |ψ^*φ|^2)` for unit vectors `ψ, φ`.
This justifies `pureTraceDist`. -/
theorem traceDist_pure {ψ φ : Fin d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    traceDist (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) = pureTraceDist ψ φ := by
  set z := star ψ ⬝ᵥ φ with hz
  set l := pureTraceDist ψ φ with hl_def
  have hN1 : Complex.normSq z ≤ 1 := normSq_dotProduct_le_one hψ hφ
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hl2 : l ^ 2 = 1 - Complex.normSq z := Real.sq_sqrt (sub_nonneg.2 hN1)
  have hφψ : star φ ⬝ᵥ ψ = starRingEnd ℂ z := star_dotProduct φ ψ
  have hrel : (l : ℂ) ^ 2 = 1 - z * starRingEnd ℂ z := by
    rw [Complex.mul_conj]; exact_mod_cast hl2
  rcases hl0.eq_or_lt with hl | hlpos
  · -- `|ψ^*φ| = 1`: the two pure states coincide
    rw [← hl]
    have hv : star (φ - z • ψ) ⬝ᵥ (φ - z • ψ) = 0 := by
      have := dotProduct_lincomb ψ φ (-z) 1 (-z) 1
      simp only [neg_smul, one_smul, neg_add_eq_sub] at this
      rw [this, hψ, hφ, hφψ, ← hz]
      have h0 : (l : ℂ) = 0 := by rw [← hl]; simp
      rw [h0] at hrel
      simp only [map_neg, map_one]
      linear_combination -hrel
    have hφ' : φ = z • ψ := sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 hv)
    have hN : z * starRingEnd ℂ z = 1 := by
      have h0 : (l : ℂ) = 0 := by rw [← hl]; simp
      rw [h0] at hrel; linear_combination hrel
    have : vecMulVec φ (star φ) = vecMulVec ψ (star ψ) := by
      rw [hφ', star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, RCLike.star_def, hN,
        one_smul]
    rw [this, traceDist_self]
  · -- `l > 0`: use the eigenvector-like vectors `a, b`
    set c : ℝ := 1 + l with hc
    set a : Fin d → ℂ := (c : ℂ) • ψ - starRingEnd ℂ z • φ with ha
    set b : Fin d → ℂ := (c : ℂ) • φ - z • ψ with hb
    have hid := pure_sub_pure_identity ψ φ c z
    have hscal : (c : ℂ) ^ 2 - z * starRingEnd ℂ z = ((2 * l * c : ℝ) : ℂ) := by
      rw [hc]; push_cast; linear_combination -hrel
    rw [hscal] at hid
    have hcl : (c : ℂ) = 1 + (l : ℂ) := by rw [hc]; push_cast; ring
    have haa : star a ⬝ᵥ a = ((2 * l ^ 2 * c : ℝ) : ℂ) := by
      have := dotProduct_lincomb ψ φ (c : ℂ) (-(starRingEnd ℂ z)) (c : ℂ) (-(starRingEnd ℂ z))
      simp only [neg_smul, ← sub_eq_add_neg] at this
      rw [this, hψ, hφ, hφψ, ← hz, Complex.conj_ofReal]
      simp only [map_neg, Complex.conj_conj]
      push_cast
      rw [hcl]
      linear_combination (-(1 + 2 * (l : ℂ))) * hrel
    have hab : star a ⬝ᵥ b = 0 := by
      have := dotProduct_lincomb ψ φ (c : ℂ) (-(starRingEnd ℂ z)) (-z) (c : ℂ)
      simp only [neg_smul, ← sub_eq_add_neg, neg_add_eq_sub] at this
      rw [this, hψ, hφ, hφψ, ← hz, Complex.conj_ofReal]
      simp only [map_neg, Complex.conj_conj]
      rw [hcl]
      linear_combination z * hrel
    have hpos : 0 < 2 * l * c := by positivity
    -- the key relation for any matrix `E`
    have key : ∀ E : Matrix (Fin d) (Fin d) ℂ,
        (star a ⬝ᵥ (E *ᵥ a)).re - (star b ⬝ᵥ (E *ᵥ b)).re =
          2 * l * c * (E * (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))).trace.re := by
      intro E
      have h3 : (E * (vecMulVec a (star a) - vecMulVec b (star b))).trace.re =
          2 * l * c * (E * (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))).trace.re := by
        rw [hid, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_pure, trace_mul_pure] at h3
      exact h3
    apply le_antisymm
    · refine traceDist_le fun E hE => ?_
      have h1 := hE.1.re_dotProduct_nonneg b
      have h2 := hE.2.re_dotProduct_nonneg a
      rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, haa] at h2
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at h1 h2
      have := key E
      have h4 : 2 * l * c * (E * (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))).trace.re ≤
          2 * l * c * l := by nlinarith
      exact le_of_mul_le_mul_left h4 hpos
    · set Na : ℝ := 2 * l ^ 2 * c with hNa_def
      have hNa : 0 < Na := by positivity
      set u : Fin d → ℂ := ((Real.sqrt Na)⁻¹ : ℂ) • a with hu_def
      have hsq : Real.sqrt Na ^ 2 = Na := Real.sq_sqrt hNa.le
      have hsq0 : Real.sqrt Na ≠ 0 := (Real.sqrt_pos.2 hNa).ne'
      have hu : star u ⬝ᵥ u = 1 := by
        rw [hu_def, star_smul, smul_dotProduct, dotProduct_smul, haa, smul_eq_mul, smul_eq_mul,
          RCLike.star_def, map_inv₀, Complex.conj_ofReal]
        have hsq0' : (Real.sqrt Na : ℂ) ≠ 0 := by exact_mod_cast hsq0
        have hNa' : (Na : ℂ) = (Real.sqrt Na : ℂ) ^ 2 := by exact_mod_cast hsq.symm
        rw [hNa']
        field_simp
      refine le_trans ?_ (le_traceDist (isEffect_pure hu))
      have h3 : (vecMulVec u (star u) * (vecMulVec a (star a) - vecMulVec b (star b))).trace.re =
          2 * l * c * (vecMulVec u (star u) *
            (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))).trace.re := by
        rw [hid, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_pure_mul_pure,
        trace_pure_mul_pure] at h3
      have hua : star u ⬝ᵥ a = (Real.sqrt Na : ℂ) := by
        rw [hu_def, star_smul, smul_dotProduct, haa, smul_eq_mul, RCLike.star_def, map_inv₀,
          Complex.conj_ofReal]
        have hsq0' : (Real.sqrt Na : ℂ) ≠ 0 := by exact_mod_cast hsq0
        have hNa' : (Na : ℂ) = (Real.sqrt Na : ℂ) ^ 2 := by exact_mod_cast hsq.symm
        rw [hNa']
        field_simp
      have hub : star u ⬝ᵥ b = 0 := by
        rw [hu_def, star_smul, smul_dotProduct, hab, smul_zero]
      simp only [hua, hub, Complex.normSq_ofReal, map_zero, Complex.ofReal_re, Complex.ofReal_zero,
        Complex.zero_re, sub_zero, Real.mul_self_sqrt hNa.le] at h3
      have h5 : 2 * l * c * l ≤ 2 * l * c * (vecMulVec u (star u) *
            (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))).trace.re := by
        rw [← h3, hNa_def]; ring_nf; rfl
      exact le_of_mul_le_mul_left h5 hpos

/-! ### Spectral refinement and the bound for mixed-state ensembles -/

/-- Spectral decomposition `A = ∑ₖ λₖ wₖ wₖ^*` of a Hermitian matrix. -/
lemma eq_sum_eigen_of_isHermitian {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = ∑ k, ((hA.eigenvalues k : ℝ) : ℂ) •
      vecMulVec (⇑(hA.eigenvectorBasis k)) (star ⇑(hA.eigenvectorBasis k)) := by
  conv_lhs => rw [hA.spectral_theorem]
  ext i j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, diagonal_apply, star_apply, IsHermitian.eigenvectorUnitary_apply,
    Pi.star_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  ring

/-- The eigenvectors in `Matrix.IsHermitian.eigenvectorBasis` are unit vectors. -/
lemma unit_eigen_of_isHermitian {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (k : Fin d) :
    star ⇑(hA.eigenvectorBasis k) ⬝ᵥ ⇑(hA.eigenvectorBasis k) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  simp [hA.eigenvectorBasis.orthonormal.1 k]

/-- Spectral refinement of a density operator into a pure-state decomposition with
nonnegative weights (the eigenvalues) and unit vectors (the eigenvectors). -/
lemma IsDensity.exists_pure_decomp {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensity A) :
    ∃ (w : Fin d → ℝ) (u : Fin d → Fin d → ℂ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ k, star (u k) ⬝ᵥ u k = 1) ∧ ∑ k, (w k : ℂ) • vecMulVec (u k) (star (u k)) = A := by
  have hH := hA.posSemidef.isHermitian
  refine ⟨hH.eigenvalues, fun k => ⇑(hH.eigenvectorBasis k),
    fun k => hA.posSemidef.eigenvalues_nonneg k, ?_, unit_eigen_of_isHermitian hH,
    (eq_sum_eigen_of_isHermitian hH).symm⟩
  have := hH.trace_eq_sum_eigenvalues
  rw [hA.trace_eq_one, RCLike.ofReal_eq_complex_ofReal] at this
  exact_mod_cast this.symm

/-- A finite *mixed-state* ensemble for `ρ`: positive weights summing to one, density
operators `ρs i`, and `ρ = ∑ i, p i • ρs i`. -/
structure IsMixedEnsemble {ι : Type*} [Fintype ι] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℝ) (ρs : ι → Matrix (Fin d) (Fin d) ℂ) : Prop where
  pos : ∀ i, 0 < p i
  sum_eq_one : ∑ i, p i = 1
  density : ∀ i, IsDensity (ρs i)
  decomp : ∑ i, (p i : ℂ) • ρs i = ρ

/-- The average trace distance `Δ` between independently sampled members of two (mixed-state)
ensembles. -/
noncomputable def avgTraceDist {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (ρs : ι → Matrix (Fin d) (Fin d) ℂ) (q : κ → ℝ)
    (σs : κ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i, ∑ j, p i * q j * traceDist (ρs i) (σs j)

/-- The bound `Δ ≤ √(1 - tr(ρσ))` for mixed-state decompositions with nonnegative weights. -/
theorem avgTraceDist_le_of_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ρs : ι → Matrix (Fin d) (Fin d) ℂ} {q : κ → ℝ}
    {σs : κ → Matrix (Fin d) (Fin d) ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hρs : ∀ i, IsDensity (ρs i))
    (hρ : ∑ i, (p i : ℂ) • ρs i = ρ)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hσs : ∀ j, IsDensity (σs j))
    (hσ : ∑ j, (q j : ℂ) • σs j = σ) :
    avgTraceDist p ρs q σs ≤ Real.sqrt (1 - overlap ρ σ) := by
  choose w u hw0 hw1 hu hdec using fun i => (hρs i).exists_pure_decomp
  choose w' v hw0' hw1' hv hdec' using fun j => (hσs j).exists_pure_decomp
  -- refine each pair of components by joint convexity
  have step1 : ∀ i j, traceDist (ρs i) (σs j) ≤
      ∑ k, ∑ l, w i k * w' j l * pureTraceDist (u i k) (v j l) := by
    intro i j
    have := traceDist_sum_sum_le (w i) (w' j) (hw0 i) (hw0' j) (hw1 i) (hw1' j)
      (fun k => vecMulVec (u i k) (star (u i k))) (fun l => vecMulVec (v j l) (star (v j l)))
    rw [hdec i, hdec' j] at this
    refine this.trans_eq ?_
    simp only [traceDist_pure (hu i _) (hv j _)]
  -- the refined pure-state ensembles
  have hP : ∀ x : ι × Fin d, 0 ≤ p x.1 * w x.1 x.2 := fun x => mul_nonneg (hp _) (hw0 _ _)
  have hQ : ∀ y : κ × Fin d, 0 ≤ q y.1 * w' y.1 y.2 := fun y => mul_nonneg (hq _) (hw0' _ _)
  have hP1 : ∑ x : ι × Fin d, p x.1 * w x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hw1, mul_one, hp1]
  have hQ1 : ∑ y : κ × Fin d, q y.1 * w' y.1 y.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hw1', mul_one, hq1]
  have hPdec : ∑ x : ι × Fin d, ((p x.1 * w x.1 x.2 : ℝ) : ℂ) •
      vecMulVec (u x.1 x.2) (star (u x.1 x.2)) = ρ := by
    rw [Fintype.sum_prod_type, ← hρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hdec i, Finset.smul_sum]
    simp_rw [Complex.ofReal_mul, mul_smul]
  have hQdec : ∑ y : κ × Fin d, ((q y.1 * w' y.1 y.2 : ℝ) : ℂ) •
      vecMulVec (v y.1 y.2) (star (v y.1 y.2)) = σ := by
    rw [Fintype.sum_prod_type, ← hσ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hdec' j, Finset.smul_sum]
    simp_rw [Complex.ofReal_mul, mul_smul]
  have hJ := avgPureTraceDist_le_of_nonneg hP hP1 (fun x => hu x.1 x.2) hPdec hQ hQ1
    (fun y => hv y.1 y.2) hQdec
  refine le_trans ?_ hJ
  unfold avgTraceDist avgPureTraceDist
  calc ∑ i, ∑ j, p i * q j * traceDist (ρs i) (σs j)
      ≤ ∑ i, ∑ j, p i * q j * ∑ k, ∑ l, w i k * w' j l * pureTraceDist (u i k) (v j l) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (step1 i j) (mul_nonneg (hp i) (hq j))
    _ = _ := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => ?_
        ring

/-- **The operational bound** `Δ ≤ √(1 - tr(ρσ))` for arbitrary finite mixed-state ensembles. -/
theorem avgTraceDist_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ρs : ι → Matrix (Fin d) (Fin d) ℂ} {q : κ → ℝ}
    {σs : κ → Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsMixedEnsemble ρ p ρs) (hσ : IsMixedEnsemble σ q σs) :
    avgTraceDist p ρs q σs ≤ Real.sqrt (1 - overlap ρ σ) :=
  avgTraceDist_le_of_nonneg (fun i => (hρ.pos i).le) hρ.sum_eq_one hρ.density hρ.decomp
    (fun j => (hσ.pos j).le) hσ.sum_eq_one hσ.density hσ.decomp

/-- A pure state `ψψ^*` (for a unit vector `ψ`) is a density operator. -/
lemma isDensity_pure {ψ : Fin d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsDensity (vecMulVec ψ (star ψ)) :=
  ⟨posSemidef_vecMulVec_self_star ψ, by rw [trace_vecMulVec, dotProduct_comm, hψ]⟩

/-- A pure-state ensemble is a mixed-state ensemble. -/
lemma IsEnsemble.isMixedEnsemble {ι : Type*} [Fintype ι] {ρ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} (h : IsEnsemble ρ p ψ) :
    IsMixedEnsemble ρ p (fun i => vecMulVec (ψ i) (star (ψ i))) :=
  ⟨h.pos, h.sum_eq_one, fun i => isDensity_pure (h.unit i), h.decomp⟩

/-- For pure-state ensembles, `avgTraceDist` is `avgPureTraceDist`. -/
lemma avgTraceDist_pure {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1) (hφ : ∀ j, star (φ j) ⬝ᵥ φ j = 1) :
    avgTraceDist p (fun i => vecMulVec (ψ i) (star (ψ i))) q
      (fun j => vecMulVec (φ j) (star (φ j))) = avgPureTraceDist p ψ q φ := by
  unfold avgTraceDist avgPureTraceDist
  simp only [traceDist_pure (hψ _) (hφ _)]

/-- An unbiased pair of pure-state ensembles attains the bound. -/
theorem avgTraceDist_eq_of_isUnbiasedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (h : IsUnbiasedPair ρ σ p ψ q φ) :
    avgTraceDist p (fun i => vecMulVec (ψ i) (star (ψ i))) q
      (fun j => vecMulVec (φ j) (star (φ j))) = Real.sqrt (1 - overlap ρ σ) := by
  rw [avgTraceDist_pure h.left.unit h.right.unit, avgPureTraceDist_eq_of_isUnbiasedPair h]

/-- The set of average trace distances `Δ` achievable by finite mixed-state ensembles of `ρ`
and `σ`. -/
def avgTraceDistValues (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  {Δ | ∃ (m n : ℕ) (p : Fin m → ℝ) (ρs : Fin m → Matrix (Fin d) (Fin d) ℂ) (q : Fin n → ℝ)
    (σs : Fin n → Matrix (Fin d) (Fin d) ℂ),
    IsMixedEnsemble ρ p ρs ∧ IsMixedEnsemble σ q σs ∧ avgTraceDist p ρs q σs = Δ}

/-- **Consequence (first half).** If an unbiased pair exists, then
`max Δ = √(1 - tr(ρσ))`, the maximum over all finite mixed-state ensembles of `ρ` and `σ`,
and it is attained by a pair of pure-state ensembles. -/
theorem isGreatest_avgTraceDistValues {ρ σ : Matrix (Fin d) (Fin d) ℂ} {M N : ℕ}
    (h : HasUnbiasedPair ρ σ M N) :
    IsGreatest (avgTraceDistValues ρ σ) (Real.sqrt (1 - overlap ρ σ)) := by
  obtain ⟨m, n, p, ψ, q, φ, -, -, hu⟩ := h
  refine ⟨⟨m, n, p, _, q, _, hu.left.isMixedEnsemble, hu.right.isMixedEnsemble,
    avgTraceDist_eq_of_isUnbiasedPair hu⟩, ?_⟩
  rintro Δ ⟨m', n', p', ρs, q', σs, hρ, hσ, rfl⟩
  exact avgTraceDist_le hρ hσ

/-- `sup Δ = √(1 - tr(ρσ))` (given an unbiased pair). -/
theorem sSup_avgTraceDistValues {ρ σ : Matrix (Fin d) (Fin d) ℂ} {M N : ℕ}
    (h : HasUnbiasedPair ρ σ M N) :
    sSup (avgTraceDistValues ρ σ) = Real.sqrt (1 - overlap ρ σ) :=
  (isGreatest_avgTraceDistValues h).csSup_eq

/-! ### Helstrom: optimal discrimination with equal priors -/

/-- Success probability of the two-outcome measurement `{E, 1 - E}` (guess `ρ` on outcome `E`,
`σ` on outcome `1 - E`) when `ρ` and `σ` are prepared with equal prior probabilities `1/2`. -/
noncomputable def successProb (E ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((E * ρ).trace.re + ((1 - E) * σ).trace.re) / 2

/-- The optimal equal-prior success probability over all two-outcome measurements. -/
noncomputable def optSuccessProb (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {P | ∃ E, IsEffect E ∧ successProb E ρ σ = P}

/-- For `tr σ = 1`, `P(E) = (1 + Re tr(E (ρ - σ)))/2`. -/
lemma successProb_eq {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.trace = 1)
    (E : Matrix (Fin d) (Fin d) ℂ) :
    successProb E ρ σ = (1 + (E * (ρ - σ)).trace.re) / 2 := by
  unfold successProb
  rw [Matrix.sub_mul, one_mul, trace_sub, hσ, Matrix.mul_sub, trace_sub, Complex.sub_re,
    Complex.sub_re, Complex.one_re]
  ring

/-- **Helstrom's formula**: the optimal equal-prior success probability is `(1 + D(ρ, σ))/2`. -/
theorem optSuccessProb_eq {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.trace = 1) :
    optSuccessProb ρ σ = (1 + traceDist ρ σ) / 2 := by
  have hbdd : BddAbove {P | ∃ E, IsEffect E ∧ successProb E ρ σ = P} := by
    refine ⟨(1 + traceDist ρ σ) / 2, ?_⟩
    rintro P ⟨E, hE, rfl⟩
    rw [successProb_eq hσ]
    linarith [le_traceDist (ρ := ρ) (σ := σ) hE]
  apply le_antisymm
  · exact csSup_le ⟨_, 0, IsEffect.zero, rfl⟩ (by
      rintro P ⟨E, hE, rfl⟩
      rw [successProb_eq hσ]
      linarith [le_traceDist (ρ := ρ) (σ := σ) hE])
  · have : traceDist ρ σ ≤ 2 * optSuccessProb ρ σ - 1 := by
      refine traceDist_le fun E hE => ?_
      have := le_csSup hbdd ⟨E, hE, rfl⟩
      rw [successProb_eq hσ] at this
      unfold optSuccessProb
      linarith
    linarith

/-- The average optimal equal-prior success probability when the preparation labels are
sampled independently from the two ensembles (and revealed). -/
noncomputable def avgOptSuccessProb {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (ρs : ι → Matrix (Fin d) (Fin d) ℂ) (q : κ → ℝ)
    (σs : κ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i, ∑ j, p i * q j * optSuccessProb (ρs i) (σs j)

/-- `P_avg = (1 + Δ)/2`. -/
lemma avgOptSuccessProb_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {ρs : ι → Matrix (Fin d) (Fin d) ℂ} {q : κ → ℝ}
    {σs : κ → Matrix (Fin d) (Fin d) ℂ} (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hσs : ∀ j, (σs j).trace = 1) :
    avgOptSuccessProb p ρs q σs = (1 + avgTraceDist p ρs q σs) / 2 := by
  unfold avgOptSuccessProb avgTraceDist
  simp only [optSuccessProb_eq (hσs _), mul_div_assoc', mul_add, mul_one, Finset.sum_div,
    Finset.sum_add_distrib, add_div]
  congr 1
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, hq1, mul_one, hp1]

/-- The set of average optimal success probabilities achievable by finite mixed-state
ensembles of `ρ` and `σ`. -/
def avgOptSuccessValues (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  {P | ∃ (m n : ℕ) (p : Fin m → ℝ) (ρs : Fin m → Matrix (Fin d) (Fin d) ℂ) (q : Fin n → ℝ)
    (σs : Fin n → Matrix (Fin d) (Fin d) ℂ),
    IsMixedEnsemble ρ p ρs ∧ IsMixedEnsemble σ q σs ∧ avgOptSuccessProb p ρs q σs = P}

/-- **Consequence (second half).** If an unbiased pair exists, the optimal equal-prior success
probability with independently sampled preparation labels is
`P_opt = (1 + √(1 - tr(ρσ)))/2`, attained by a pair of pure-state ensembles. -/
theorem isGreatest_avgOptSuccessValues {ρ σ : Matrix (Fin d) (Fin d) ℂ} {M N : ℕ}
    (h : HasUnbiasedPair ρ σ M N) :
    IsGreatest (avgOptSuccessValues ρ σ) ((1 + Real.sqrt (1 - overlap ρ σ)) / 2) := by
  obtain ⟨⟨m, n, p, ρs, q, σs, hρ, hσ, hΔ⟩, hmax⟩ := isGreatest_avgTraceDistValues h
  refine ⟨⟨m, n, p, ρs, q, σs, hρ, hσ, ?_⟩, ?_⟩
  · rw [avgOptSuccessProb_eq hρ.sum_eq_one hσ.sum_eq_one (fun j => (hσ.density j).trace_eq_one),
      hΔ]
  · rintro P ⟨m', n', p', ρs', q', σs', hρ', hσ', rfl⟩
    rw [avgOptSuccessProb_eq hρ'.sum_eq_one hσ'.sum_eq_one
      (fun j => (hσ'.density j).trace_eq_one)]
    have := hmax ⟨m', n', p', ρs', q', σs', hρ', hσ', rfl⟩
    linarith

/-! ### Agreement with the spectral formula `D(ρ, σ) = ½ ∑ |λ_k(ρ - σ)|` -/

/-- Completeness of an orthonormal eigenbasis: `∑ₖ wₖ wₖ^* = 1`. -/
lemma sum_eigen_eq_one {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∑ k, vecMulVec (⇑(hA.eigenvectorBasis k)) (star ⇑(hA.eigenvectorBasis k)) = 1 := by
  have hU := (mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2)
  rw [← hU]
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, star_apply,
    IsHermitian.eigenvectorUnitary_apply, Pi.star_apply]

/-- The trace distance is the sum of the positive eigenvalues of `X - Y`. -/
theorem traceDist_eq_sum_max_eigenvalues {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hH : (X - Y).IsHermitian) :
    traceDist X Y = ∑ k, max (hH.eigenvalues k) 0 := by
  have hdec := eq_sum_eigen_of_isHermitian hH
  have hunit := unit_eigen_of_isHermitian hH
  apply le_antisymm
  · refine traceDist_le fun E hE => ?_
    conv_lhs => rw [hdec]
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_mul_pure]
    have h0 := hE.1.re_dotProduct_nonneg ⇑(hH.eigenvectorBasis k)
    have h1 := hE.2.re_dotProduct_nonneg ⇑(hH.eigenvectorBasis k)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hunit k] at h1
    simp only [RCLike.re_to_complex, Complex.one_re] at h0 h1
    rcases le_total 0 (hH.eigenvalues k) with hk | hk
    · rw [max_eq_left hk]; nlinarith
    · rw [max_eq_right hk]; nlinarith
  · set E : Matrix (Fin d) (Fin d) ℂ :=
      ∑ k, if 0 < hH.eigenvalues k then
        vecMulVec (⇑(hH.eigenvectorBasis k)) (star ⇑(hH.eigenvectorBasis k)) else 0 with hE_def
    have hE : IsEffect E := by
      refine ⟨posSemidef_sum _ fun k _ => ?_, ?_⟩
      · split_ifs
        · exact posSemidef_vecMulVec_self_star _
        · exact PosSemidef.zero
      · have : 1 - E = ∑ k, if 0 < hH.eigenvalues k then 0 else
            vecMulVec (⇑(hH.eigenvectorBasis k)) (star ⇑(hH.eigenvectorBasis k)) := by
          rw [← sum_eigen_eq_one hH, hE_def, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        rw [this]
        refine posSemidef_sum _ fun k _ => ?_
        split_ifs
        · exact PosSemidef.zero
        · exact posSemidef_vecMulVec_self_star _
    refine le_trans (le_of_eq ?_) (le_traceDist hE)
    rw [hE_def, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [max_eq_left hk.le, trace_mul_comm, trace_mul_pure, hH.mulVec_eigenvectorBasis,
        dotProduct_smul, hunit k, RCLike.real_smul_eq_coe_mul, mul_one,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    · rw [max_eq_right (not_lt.1 hk), Matrix.zero_mul, trace_zero, Complex.zero_re]

/-- **Spectral formula.** For `X - Y` Hermitian with `tr X = tr Y` (e.g. two density operators),
the trace distance is half the sum of the absolute values of the eigenvalues of `X - Y`,
i.e. `½ ‖X - Y‖₁`. -/
theorem traceDist_eq_half_sum_abs_eigenvalues {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hH : (X - Y).IsHermitian) (htr : X.trace = Y.trace) :
    traceDist X Y = (1 / 2) * ∑ k, |hH.eigenvalues k| := by
  rw [traceDist_eq_sum_max_eigenvalues hH]
  have hsum : ∑ k, hH.eigenvalues k = 0 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [trace_sub, htr, sub_self, RCLike.ofReal_eq_complex_ofReal] at this
    exact_mod_cast this.symm
  have : ∀ k, max (hH.eigenvalues k) 0 = (|hH.eigenvalues k| + hH.eigenvalues k) / 2 := by
    intro k
    rcases le_total 0 (hH.eigenvalues k) with hk | hk
    · rw [max_eq_left hk, abs_of_nonneg hk]; ring
    · rw [max_eq_right hk, abs_of_nonpos hk]; ring
  simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, hsum]
  ring

/-- The spectral formula for two density operators. -/
theorem traceDist_eq_half_sum_abs_eigenvalues_of_isDensity {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    traceDist ρ σ = (1 / 2) *
      ∑ k, |(hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian).eigenvalues k| :=
  traceDist_eq_half_sum_abs_eigenvalues _ (by rw [hρ.trace_eq_one, hσ.trace_eq_one])

end PuseyRudolph
