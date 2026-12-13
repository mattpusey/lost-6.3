/-
The zeros of the model map `Φ₀` are exactly the signed permutation matrices: if `MᵀM = 1` and
`MᵀΛM` is diagonal then every column of `M` is an eigenvector of `Λ`, hence `± e_{π j}`.
-/
import PuseyRudolph.Topology.Model.ModelMap

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

lemma exists_signedPerm_of_orth_diag (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1)
    (hD : ∀ i j, i ≠ j → (Uᵀ * Lam * U : Matrix (Fin d) (Fin d) ℝ) i j = 0) : ∃ π s, U = signedPerm π s := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  set D := Uᵀ * Lam * U with hDdef
  have hLU : Lam * U = U * D := by
    simp only [hDdef, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have key : ∀ i j, lam i * U i j = U i j * D j j := by
    intro i j
    have := congrFun (congrFun hLU i) j
    rw [Lam, diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single j] at this
    · exact this
    · intro k _ hk; rw [hD k j hk, mul_zero]
    · simp
  have uniq : ∀ i i' j, U i j ≠ 0 → U i' j ≠ 0 → i = i' := by
    intro i i' j h h'
    have e1 : lam i = D j j := by
      have := key i j
      rw [mul_comm (U i j)] at this
      exact mul_right_cancel₀ h this
    have e2 : lam i' = D j j := by
      have := key i' j
      rw [mul_comm (U i' j)] at this
      exact mul_right_cancel₀ h' this
    exact lam_injective (e1.trans e2.symm)
  have col : ∀ j, ∑ i, U i j * U i j = 1 := fun j => by
    have := congrFun (congrFun hU j) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have ex : ∀ j, ∃ i, U i j ≠ 0 := by
    intro j
    by_contra h
    have h' : ∀ i, U i j = 0 := fun i => not_not.1 fun hi => h ⟨i, hi⟩
    have := col j
    simp [h'] at this
  choose f hf using ex
  have zero : ∀ i j, i ≠ f j → U i j = 0 := fun i j hi => by
    by_contra h
    exact hi (uniq _ _ _ h (hf j))
  have entry : ∀ j, U (f j) j * U (f j) j = 1 := by
    intro j
    rw [← col j, Finset.sum_eq_single (f j)]
    · intro i _ hi; rw [zero i j hi, zero_mul]
    · simp
  have finj : Function.Injective f := by
    intro j j' hjj'
    by_contra hne
    have := congrFun (congrFun hU j) j'
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Finset.sum_eq_single (f j)] at this
    · simp only [transpose_apply] at this
      rcases mul_eq_zero.1 this with h | h
      · exact hf j h
      · rw [hjj'] at h; exact hf j' h
    · intro i _ hi; simp [transpose_apply, zero i j hi]
    · simp
  let π : Equiv.Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)
  have sgn : ∀ j, U (f j) j = 1 ∨ U (f j) j = -1 := fun j => mul_self_eq_one_iff.mp (entry j)
  let s : Fin d → ℤˣ := fun j => if U (f j) j = 1 then 1 else -1
  refine ⟨π, s, ?_⟩
  ext i j
  rw [signedPerm_apply]
  have hπ : π j = f j := rfl
  rw [hπ]
  by_cases h : f j = i
  · subst h
    rw [ite_eq_left rfl]
    rcases sgn j with h1 | h1
    · simp [s, h1, sg]
    · have : U (f j) j ≠ 1 := by rw [h1]; norm_num
      simp only [s, ite_eq_right this, h1, sg, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one]
  · rw [ite_eq_right h]
    exact zero i j (Ne.symm h)

/-- A zero of the model map is a signed permutation matrix, i.e. lies in the orbit of `1`. -/
lemma exists_smul_eq_eye_of_phi0_eq_zero (u : Vec d) (h : phi0 u = 0) :
    ∃ g : W d, g • u = eye := by
  have h1 := congrArg (fun v : V d => (v : Vec d × Vec d).1) h
  have h2 := congrArg (fun v : V d => (v : Vec d × Vec d).2) h
  simp only [coe_phi0, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero,
    ofMat_eq_zero_iff, sub_eq_zero] at h1 h2
  obtain ⟨π, s, hU⟩ := exists_signedPerm_of_orth_diag (toMat u) h1 (fun i j hij => by
    have := congrFun (congrFun h2 i) j
    rwa [offM_apply, ite_eq_right hij] at this)
  refine ⟨ofSP π s, ?_⟩
  rw [smul_def, P_ofSP, ← hU, hU, signedPerm_mul_transpose]
  rfl

end PuseyRudolph.Model
