/-
Page 1 of the paper: "What the construction needs to achieve", equations (2)–(3).
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- Statement of the sign lemma (equation (4)) in dimension `d`, as proved in
`PuseyRudolph.SignLemma` from the orthogonal-group zero theorem. -/
def SignLemmaStatement (d : ℕ) : Prop :=
  ∀ (A B : Matrix (Fin d) (Fin d) ℝ), A.PosDef → B.IsSymm →
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (w : Fin m → ℝ) (z : Fin m → Fin d → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ m ≤ boundLeft d ∧
      (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧
      ∑ k, w k • vecMulVec (z k) (z k) = A ∧
      (∀ k, z k ⬝ᵥ B *ᵥ z k = (A * B).trace) ∧
      (∀ k j, ((Uᵀ *ᵥ z k) j) ^ 2 = (Uᵀ * A * U) j j)

/-- Simultaneous congruence: for positive definite `ρ, σ` there is an invertible `T` with
`T Tᴴ = σ` and `Tᴴ ρ T` real diagonal with positive entries.  Concretely
`T = σ^{1/2} V` (up to a unitary factor), where `V` diagonalises `A = σ^{1/2} ρ σ^{1/2}`;
this makes explicit the paper's "work in an orthonormal eigenbasis of `A`". -/
lemma exists_congruence (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ∃ (T : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ), IsUnit T ∧ T * Tᴴ = σ ∧
      Tᴴ * ρ * T = diagonal (fun i => (lam i : ℂ)) ∧ ∀ i, 0 < lam i := by
  set W : Matrix (Fin d) (Fin d) ℂ := (hσ.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    with hW
  set μ := hσ.1.eigenvalues with hμ
  have hσW : σ = W * diagonal (fun i => (μ i : ℂ)) * Wᴴ := by
    conv_lhs => rw [hσ.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    rfl
  set D : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) with hD
  set S := W * D with hS
  have hDD : D * Dᴴ = diagonal (fun i => (μ i : ℂ)) := by
    rw [hD, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_pos i).le]
  have hSS : S * Sᴴ = σ := by
    rw [hσW, hS, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD,
      ← Matrix.mul_assoc]
  have hSu : IsUnit S := by
    have h1 : IsUnit (S * Sᴴ).det := by rw [hSS]; exact (isUnit_iff_isUnit_det σ).mp hσ.isUnit
    rw [det_mul] at h1
    exact (isUnit_iff_isUnit_det S).mpr (isUnit_of_mul_isUnit_left h1)
  -- `A = Sᴴ ρ S` is positive definite; diagonalise it.
  have hA : (Sᴴ * ρ * S).PosDef := hρ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hSu)
  set V : Matrix (Fin d) (Fin d) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    with hV
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have hdiag : Vᴴ * (Sᴴ * ρ * S) * V = diagonal (fun i => (hA.1.eigenvalues i : ℂ)) := by
    have h := hA.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  refine ⟨S * V, hA.1.eigenvalues, hSu.mul Unitary.isUnit_coe, ?_, ?_, hA.eigenvalues_pos⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVV, Matrix.one_mul, hSS]
  · rw [← hdiag, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **Page 1, equation (3).** For positive definite states, the sign lemma yields an ensemble
for `ρ` and columns `w_j` with `∑ w_j w_j^* = σ` all of whose overlaps are real with a fixed
square. -/
theorem hasRealOverlapStructure_of_posDef (hs : SignLemmaStatement d)
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosDef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosDef) (hσ1 : σ.trace = 1) :
    HasRealOverlapStructure ρ σ (boundLeft d) := by
  obtain ⟨T, lam, hTu, hTT, hTρT, hlam⟩ := exists_congruence ρ σ hρ hσ
  have hTdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hTu
  set Ti := T⁻¹ with hTi
  have hTiT : Ti * T = 1 := nonsing_inv_mul T hTdet
  have hTTi : T * Ti = 1 := mul_nonsing_inv T hTdet
  set C := Ti * Tiᴴ with hC
  have hCh : C.IsHermitian := isHermitian_mul_conjTranspose_self Ti
  set B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (C i j).re with hB
  have hBsymm : B.IsSymm := by
    apply IsSymm.ext
    intro i j
    simp only [hB, of_apply]
    rw [← hCh.apply i j]
    simp
  have hΛ : (diagonal lam).PosDef := PosDef.diagonal hlam
  have hc : (diagonal (fun i => (lam i : ℂ)) * C).trace = 1 := by
    rw [← hTρT, hC]
    calc (Tᴴ * ρ * T * (Ti * Tiᴴ)).trace = (Tᴴ * ρ * (T * Ti) * Tiᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (Tᴴ * (ρ * Tiᴴ)).trace := by rw [hTTi, Matrix.mul_one, Matrix.mul_assoc]
    _ = (ρ * Tiᴴ * Tᴴ).trace := by rw [trace_mul_comm]
    _ = ρ.trace := by
          rw [Matrix.mul_assoc, ← conjTranspose_mul, hTTi, conjTranspose_one, Matrix.mul_one]
    _ = 1 := hρ1
  have htr : ((diagonal lam) * B).trace = 1 := by
    have := congrArg Complex.re hc
    simpa [trace, diagonal_mul, Complex.re_sum, hB] using this
  obtain ⟨U, m, wt, z, hU, hm, hwpos, hwsum, hdec, hzB, hUz⟩ := hs (diagonal lam) B hΛ hBsymm
  set zc : Fin m → Fin d → ℂ := fun k i => (z k i : ℂ) with hzc
  have hzc_star : ∀ k, star (zc k) = zc k := by intro k; funext i; simp [hzc]
  set Uc : Matrix (Fin d) (Fin d) ℂ := U.map (fun x => (x : ℂ)) with hUc
  set N := T * Uc with hN
  have hUU : Uc * Ucᴴ = 1 := by
    have h := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
    ext i j
    have := congrFun (congrFun h i) j
    simp [Matrix.mul_apply, hUc, Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  have hNN : N * Nᴴ = σ := by
    rw [hN, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uc, hUU, Matrix.one_mul, hTT]
  have hNu : IsUnit N := by
    have h1 : IsUnit (N * Nᴴ).det := by rw [hNN]; exact (isUnit_iff_isUnit_det σ).mp hσ.isUnit
    rw [det_mul] at h1
    exact (isUnit_iff_isUnit_det N).mpr (isUnit_of_mul_isUnit_left h1)
  have hdecC : ∑ k, (wt k : ℂ) • vecMulVec (zc k) (zc k) = diagonal (fun i => (lam i : ℂ)) := by
    ext i j
    have := congrFun (congrFun hdec i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      diagonal_apply, hzc] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  refine ⟨m, wt, fun k => Tiᴴ *ᵥ zc k, N.col, fun j => (Uᵀ * diagonal lam * U) j j, hm,
    ⟨hwpos, hwsum, ?_, ?_⟩, ?_, linearIndependent_cols_of_isUnit hNu, ?_⟩
  · intro k
    have hre : (star (Tiᴴ *ᵥ zc k) ⬝ᵥ (Tiᴴ *ᵥ zc k)) = zc k ⬝ᵥ (C *ᵥ zc k) := by
      rw [star_mulVec, hzc_star, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
    apply Complex.ext
    · rw [hre, Complex.one_re]
      have := hzB k
      rw [htr] at this
      rw [← this]
      simp [dotProduct, mulVec, Complex.re_sum, hB, hzc]
    · rw [Complex.one_im]
      exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).2.symm
  · have hvv : ∀ k, vecMulVec (Tiᴴ *ᵥ zc k) (star (Tiᴴ *ᵥ zc k)) =
        Tiᴴ * vecMulVec (zc k) (zc k) * Ti := by
      intro k
      rw [star_mulVec, hzc_star, conjTranspose_conjTranspose, mul_vecMulVec, vecMulVec_mul]
    simp_rw [hvv]
    calc ∑ k, (wt k : ℂ) • (Tiᴴ * vecMulVec (zc k) (zc k) * Ti)
        = Tiᴴ * (∑ k, (wt k : ℂ) • vecMulVec (zc k) (zc k)) * Ti := by
          rw [Finset.mul_sum, Finset.sum_mul]; simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = Tiᴴ * (Tᴴ * ρ * T) * Ti := by rw [hdecC, hTρT]
      _ = ρ := by
          simp only [← Matrix.mul_assoc]
          rw [← conjTranspose_mul, hTTi, conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc,
            hTTi, Matrix.mul_one]
  · rw [← hNN]
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, col_apply]
  · intro k j
    have hov : star (Tiᴴ *ᵥ zc k) ⬝ᵥ N.col j = ((Uᵀ *ᵥ z k) j : ℂ) := by
      have hcol : N.col j = T *ᵥ Uc.col j := by
        ext i; simp [hN, col_apply, Matrix.mul_apply, mulVec, dotProduct]
      rw [hcol, star_mulVec, hzc_star, conjTranspose_conjTranspose, ← dotProduct_mulVec,
        mulVec_mulVec, hTiT, one_mulVec]
      simp [dotProduct, mulVec, hzc, hUc, col_apply, mul_comm]
    rw [hov, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hUz k j⟩

end PuseyRudolph
