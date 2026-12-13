/-
The model map `Φ₀(M) = (MᵀM - 1, off(MᵀΛM))`, its linearisation `L` at the identity (a linear
isomorphism `Vec d ≃ V`), and the quadratic remainder `Q`.
-/
import PuseyRudolph.Topology.Model.Target

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-- The eigenvalues `1, …, d` of `Λ`. -/
def lam (i : Fin d) : ℝ := ((i : ℕ) : ℝ) + 1

lemma lam_injective : Function.Injective (lam (d := d)) := by
  intro i j h
  simp only [lam, add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

lemma lam_sub_ne_zero {i j : Fin d} (h : i ≠ j) : lam i - lam j ≠ 0 :=
  sub_ne_zero.2 fun h' => h (lam_injective h')

/-- `Λ = diag(1, …, d)`. -/
def Lam : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam

lemma Lam_transpose : (Lam : Matrix (Fin d) (Fin d) ℝ)ᵀ = Lam := diagonal_transpose _

lemma offM_Lam : offM (Lam : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j
  simp only [offM_apply, Lam]
  split_ifs with h
  · rfl
  · exact diagonal_apply_ne _ h

lemma offM_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : offM (c • A) = c • offM A := by
  ext i j; simp only [offM_apply, Matrix.smul_apply]; split_ifs <;> simp

lemma ofMat_symm {M : Matrix (Fin d) (Fin d) ℝ} (h : Mᵀ = M) (i j : Fin d) :
    ofMat M (j, i) = ofMat M (i, j) := by
  simpa using congrFun (congrFun h i) j

lemma ofMat_offM_symm {M : Matrix (Fin d) (Fin d) ℝ} (h : Mᵀ = M) (i j : Fin d) :
    ofMat (offM M) (j, i) = ofMat (offM M) (i, j) := by
  simp only [ofMat_apply, offM_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]; simpa using congrFun (congrFun h i) j

lemma ofMat_offM_diag (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ofMat (offM M) (i, i) = 0 := by
  simp

lemma mem_Sd_of {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (ofMat A, ofMat (offM B)) ∈ Sd d :=
  ⟨ofMat_symm hA, ofMat_offM_symm hB, ofMat_offM_diag B⟩

/-! ### The model map -/

lemma gram_symm (U : Matrix (Fin d) (Fin d) ℝ) : (Uᵀ * U - 1)ᵀ = Uᵀ * U - 1 := by
  rw [transpose_sub, transpose_mul, transpose_transpose, transpose_one]

lemma lamForm_symm (U : Matrix (Fin d) (Fin d) ℝ) : (Uᵀ * Lam * U)ᵀ = Uᵀ * Lam * U := by
  rw [transpose_mul, transpose_mul, transpose_transpose, Lam_transpose, Matrix.mul_assoc]

/-- The model map `Φ₀(M) = (MᵀM - 1, off(MᵀΛM))`. -/
def phi0 (u : Vec d) : V d :=
  ⟨(ofMat ((toMat u)ᵀ * toMat u - 1), ofMat (offM ((toMat u)ᵀ * Lam * toMat u))),
    mem_Sd_of (gram_symm _) (lamForm_symm _)⟩

@[simp] lemma coe_phi0 (u : Vec d) : ((phi0 u : V d) : Vec d × Vec d) =
    (ofMat ((toMat u)ᵀ * toMat u - 1), ofMat (offM ((toMat u)ᵀ * Lam * toMat u))) := rfl

lemma continuous_phi0 : Continuous (phi0 (d := d)) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ ?_
  · exact continuous_ofMat.comp
      ((continuous_toMat.matrix_transpose.matrix_mul continuous_toMat).sub continuous_const)
  · exact continuous_ofMat.comp (continuous_offM.comp
      ((continuous_toMat.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_toMat))

lemma phi0_smul (g : W d) (u : Vec d) : phi0 (g • u) = rho d g (phi0 u) := by
  apply Subtype.ext
  rw [coe_rho, coe_phi0, coe_phi0, toMat_smulW]
  simp only [conjL_apply, toMat_ofMat]
  have e : (toMat u * (P g)ᵀ)ᵀ = P g * (toMat u)ᵀ := by rw [transpose_mul, transpose_transpose]
  rw [e]
  congr 1
  · congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, P_mul_transpose]
    simp only [Matrix.mul_assoc]
  · rw [← offM_conj]
    congr 2
    simp only [Matrix.mul_assoc]

/-! ### The linearisation -/

/-- `L X = (X + Xᵀ, off(ΛX + XᵀΛ))`, valued in `Vec d × Vec d`. -/
def Lpre : Vec d →ₗ[ℝ] Vec d × Vec d where
  toFun x := (ofMat (toMat x + (toMat x)ᵀ), ofMat (offM (Lam * toMat x + (toMat x)ᵀ * Lam)))
  map_add' x y := by
    simp only [toMat_add, transpose_add, Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk,
      ← ofMat_add, ← offM_add]
    congr 2 <;> abel_nf
  map_smul' c x := by
    show (ofMat (c • toMat x + (c • toMat x)ᵀ),
        ofMat (offM (Lam * (c • toMat x) + (c • toMat x)ᵀ * Lam))) =
      c • (ofMat (toMat x + (toMat x)ᵀ), ofMat (offM (Lam * toMat x + (toMat x)ᵀ * Lam)))
    rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add, offM_smul,
      ofMat_smul, ofMat_smul, Prod.smul_mk]

lemma Lpre_mem (x : Vec d) : Lpre x ∈ Sd d :=
  mem_Sd_of (by rw [transpose_add, transpose_transpose, add_comm])
    (by rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, Lam_transpose,
      add_comm])

/-- The linearisation `L` of the model map at the identity. -/
def L0 : Vec d →ₗ[ℝ] V d := LinearMap.codRestrict (Sd d) Lpre Lpre_mem

@[simp] lemma coe_L0 (x : Vec d) : ((L0 x : V d) : Vec d × Vec d) =
    (ofMat (toMat x + (toMat x)ᵀ), ofMat (offM (Lam * toMat x + (toMat x)ᵀ * Lam))) := rfl

lemma L0_apply_snd (x : Vec d) (i j : Fin d) :
    ((L0 x : V d) : Vec d × Vec d).2 (i, j) =
      if i = j then 0 else lam i * x (i, j) + x (j, i) * lam j := by
  simp [Lam, diagonal_mul, mul_diagonal]

lemma L0_injective : Function.Injective (L0 (d := d)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : ∀ i j, x (i, j) + x (j, i) = 0 := fun i j => by
    have := congrFun (congrArg (fun v : V d => (v : Vec d × Vec d).1) hx) (i, j)
    simpa using this
  have h2 : ∀ i j, i ≠ j → lam i * x (i, j) + x (j, i) * lam j = 0 := fun i j hij => by
    have := congrFun (congrArg (fun v : V d => (v : Vec d × Vec d).2) hx) (i, j)
    rw [L0_apply_snd, ite_eq_right hij] at this
    simpa using this
  funext ⟨i, j⟩
  by_cases hij : i = j
  · subst hij; have := h1 i i; simp only [Pi.zero_apply]; linarith
  · have h3 := h2 i j hij
    have h4 : x (j, i) = - x (i, j) := by linarith [h1 i j]
    rw [h4] at h3
    have h5 : (lam i - lam j) * x (i, j) = 0 := by linarith
    simpa [lam_sub_ne_zero hij] using h5

lemma L0_surjective : Function.Surjective (L0 (d := d)) := by
  rintro ⟨⟨a, b⟩, ha1, hb1, hb2⟩
  let x : Vec d := fun p => a p / 2 + if p.1 = p.2 then 0 else
    (b p - (lam p.1 + lam p.2) * a p / 2) / (lam p.1 - lam p.2)
  refine ⟨x, Subtype.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_))⟩
  · obtain ⟨i, j⟩ := p
    show x (i, j) + x (j, i) = a (i, j)
    by_cases hij : i = j
    · subst hij; simp only [x, ite_true]; ring
    · have hne := lam_sub_ne_zero hij
      have hne' := lam_sub_ne_zero (Ne.symm hij)
      simp only [x, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      have e1 : a (j, i) = a (i, j) := ha1 i j
      have e2 : b (j, i) = b (i, j) := hb1 i j
      rw [e1, e2]
      field_simp
      ring
  · obtain ⟨i, j⟩ := p
    rw [L0_apply_snd]
    show _ = b (i, j)
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact (hb2 i).symm
    · have hne := lam_sub_ne_zero hij
      have hne' := lam_sub_ne_zero (Ne.symm hij)
      rw [ite_eq_right hij]
      simp only [x, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      have e1 : a (j, i) = a (i, j) := ha1 i j
      have e2 : b (j, i) = b (i, j) := hb1 i j
      rw [e1, e2]
      field_simp
      ring

/-- `L` as a linear equivalence. -/
noncomputable def Leq : Vec d ≃ₗ[ℝ] V d :=
  LinearEquiv.ofBijective L0 ⟨L0_injective, L0_surjective⟩

lemma Leq_apply (x : Vec d) : Leq x = L0 x := rfl

lemma finrank_V : Module.finrank ℝ (V d) = Fintype.card (Fin d × Fin d) := by
  rw [← (Leq (d := d)).finrank_eq, Module.finrank_fintype_fun_eq_card]

lemma exists_bound_Leq_symm : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : V d, ‖Leq.symm v‖ ≤ K * ‖v‖ := by
  let T : V d →L[ℝ] Vec d :=
    LinearMap.toContinuousLinearMap ((Leq (d := d)).symm : V d →ₗ[ℝ] Vec d)
  exact ⟨‖T‖, T.opNorm_nonneg, fun v => T.le_opNorm v⟩

lemma continuous_L0 : Continuous (L0 (d := d)) := LinearMap.continuous_of_finiteDimensional _

/-! ### The quadratic remainder -/

/-- The bilinear map `(X, Y) ↦ (XᵀY, off(XᵀΛY))`. -/
def Bpre : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] Vec d × Vec d :=
  LinearMap.mk₂ ℝ
    (fun x y => (ofMat ((toMat x)ᵀ * toMat y), ofMat (offM ((toMat x)ᵀ * Lam * toMat y))))
    (fun x x' y => by
      simp only [toMat_add, transpose_add, Matrix.add_mul, offM_add, ofMat_add, Prod.mk_add_mk])
    (fun c x y => by
      simp only [toMat_smul, transpose_smul, Matrix.smul_mul, offM_smul, ofMat_smul,
        Prod.smul_mk])
    (fun x y y' => by
      simp only [toMat_add, Matrix.mul_add, offM_add, ofMat_add, Prod.mk_add_mk])
    (fun c x y => by
      simp only [toMat_smul, Matrix.mul_smul, offM_smul, ofMat_smul, Prod.smul_mk])

lemma Bpre_apply (x y : Vec d) : Bpre x y =
    (ofMat ((toMat x)ᵀ * toMat y), ofMat (offM ((toMat x)ᵀ * Lam * toMat y))) := rfl

/-- The quadratic remainder `Q(X) = (XᵀX, off(XᵀΛX))`. -/
def Qv (x : Vec d) : V d :=
  ⟨Bpre x x, mem_Sd_of (by rw [transpose_mul, transpose_transpose]) (lamForm_symm _)⟩

@[simp] lemma coe_Qv (x : Vec d) : ((Qv x : V d) : Vec d × Vec d) = Bpre x x := rfl

lemma continuous_Qv : Continuous (Qv (d := d)) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ ?_
  · exact continuous_ofMat.comp (continuous_toMat.matrix_transpose.matrix_mul continuous_toMat)
  · exact continuous_ofMat.comp (continuous_offM.comp
      ((continuous_toMat.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_toMat))

lemma exists_bound_Qv : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, ‖Qv x‖ ≤ C * ‖x‖ ^ 2 := by
  let B' : Vec d →L[ℝ] Vec d →L[ℝ] Vec d × Vec d :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (Vec d →ₗ[ℝ] Vec d × Vec d) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
        Bpre)
  refine ⟨‖B'‖, B'.opNorm_nonneg, fun x => ?_⟩
  have h := B'.le_opNorm₂ x x
  have e : ‖Qv x‖ = ‖B' x x‖ := rfl
  rw [e, sq, ← mul_assoc]
  exact h

lemma phi0_eye_add (x : Vec d) : phi0 (eye + x) = L0 x + Qv x := by
  apply Subtype.ext
  rw [Submodule.coe_add, coe_phi0, coe_L0, coe_Qv, Bpre_apply]
  have hx : toMat (eye + x) = 1 + toMat x := rfl
  rw [hx, Prod.mk_add_mk, ← ofMat_add, ← ofMat_add, ← offM_add]
  congr 2
  · simp only [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  · have : (1 + toMat x)ᵀ * Lam * (1 + toMat x) =
        Lam + ((Lam * toMat x + (toMat x)ᵀ * Lam) + (toMat x)ᵀ * Lam * toMat x) := by
      simp only [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one]
      abel
    rw [this, offM_add, offM_Lam, zero_add]

end PuseyRudolph.Model
