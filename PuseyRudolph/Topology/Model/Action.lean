/-
Matrices as functions on pairs (`Vec d`), and the left action `g • M = M Pᵀ` of the group `W`
of signed permutation matrices on them.
-/
import PuseyRudolph.Topology.Model.SignedPerm

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-- Real `d × d` matrices written as functions on pairs of indices. -/
abbrev Vec (d : ℕ) := Fin d × Fin d → ℝ

/-- A function on pairs as a matrix. -/
def toMat (u : Vec d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => u (i, j)

/-- A matrix as a function on pairs. -/
def ofMat (M : Matrix (Fin d) (Fin d) ℝ) : Vec d := fun p => M p.1 p.2

@[simp] lemma toMat_apply (u : Vec d) (i j : Fin d) : toMat u i j = u (i, j) := rfl
@[simp] lemma ofMat_apply (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d × Fin d) :
    ofMat M p = M p.1 p.2 := rfl
@[simp] lemma toMat_ofMat (M : Matrix (Fin d) (Fin d) ℝ) : toMat (ofMat M) = M := rfl
@[simp] lemma ofMat_toMat (u : Vec d) : ofMat (toMat u) = u := rfl
@[simp] lemma ofMat_add (M N : Matrix (Fin d) (Fin d) ℝ) : ofMat (M + N) = ofMat M + ofMat N := rfl
@[simp] lemma ofMat_sub (M N : Matrix (Fin d) (Fin d) ℝ) : ofMat (M - N) = ofMat M - ofMat N := rfl
@[simp] lemma ofMat_smul (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : ofMat (c • M) = c • ofMat M :=
  rfl
@[simp] lemma ofMat_zero : ofMat (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := rfl
@[simp] lemma toMat_add (u v : Vec d) : toMat (u + v) = toMat u + toMat v := rfl
@[simp] lemma toMat_sub (u v : Vec d) : toMat (u - v) = toMat u - toMat v := rfl
@[simp] lemma toMat_smul (c : ℝ) (u : Vec d) : toMat (c • u) = c • toMat u := rfl
@[simp] lemma toMat_zero : toMat (0 : Vec d) = 0 := rfl

lemma ofMat_injective : Function.Injective (ofMat (d := d)) := fun M N h => by
  rw [← toMat_ofMat M, h, toMat_ofMat]

lemma toMat_injective : Function.Injective (toMat (d := d)) := fun u v h => by
  rw [← ofMat_toMat u, h, ofMat_toMat]

@[simp] lemma ofMat_eq_zero_iff (M : Matrix (Fin d) (Fin d) ℝ) : ofMat M = 0 ↔ M = 0 :=
  ⟨fun h => ofMat_injective (h.trans ofMat_zero.symm), fun h => h ▸ ofMat_zero⟩

lemma continuous_toMat : Continuous (toMat (d := d)) :=
  continuous_matrix fun _ _ => continuous_apply _

lemma continuous_ofMat : Continuous (ofMat (d := d)) :=
  continuous_pi fun p => continuous_id.matrix_elem p.1 p.2

/-- The identity matrix in `Vec d`. -/
def eye : Vec d := ofMat 1

lemma norm_eye_le : ‖(eye : Vec d)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
  simp only [eye, ofMat_apply, Matrix.one_apply]
  split_ifs <;> simp

/-! ### The action -/

instance : MulAction (W d) (Vec d) where
  smul g u := ofMat (toMat u * (P g)ᵀ)
  one_smul u := by
    show ofMat (toMat u * (P 1)ᵀ) = u
    simp [P_one]
  mul_smul g h u := by
    show ofMat (toMat u * (P (g * h))ᵀ) = ofMat (toMat (ofMat (toMat u * (P h)ᵀ)) * (P g)ᵀ)
    rw [P_mul, transpose_mul, toMat_ofMat, Matrix.mul_assoc]

lemma smul_def (g : W d) (u : Vec d) : g • u = ofMat (toMat u * (P g)ᵀ) := rfl

lemma toMat_smulW (g : W d) (u : Vec d) : toMat (g • u) = toMat u * (P g)ᵀ := rfl

lemma smul_addW (g : W d) (u v : Vec d) : g • (u + v) = g • u + g • v := by
  simp [smul_def, Matrix.add_mul]

lemma smul_subW (g : W d) (u v : Vec d) : g • (u - v) = g • u - g • v := by
  simp [smul_def, Matrix.sub_mul]

lemma smul_realW (g : W d) (c : ℝ) (u : Vec d) : g • (c • u) = c • (g • u) := by
  simp [smul_def]

lemma smul_zeroW (g : W d) : g • (0 : Vec d) = 0 := by
  simp [smul_def]

lemma continuous_smulW (g : W d) : Continuous fun u : Vec d => g • u :=
  continuous_ofMat.comp (continuous_toMat.matrix_mul continuous_const)

lemma smul_apply_signed (g : W d) : ∃ (e : Equiv.Perm (Fin d × Fin d)) (ε : Fin d × Fin d → ℤˣ),
    ∀ (u : Vec d) (p : Fin d × Fin d), (g • u) p = sg (ε p) * u (e p) := by
  obtain ⟨π, s, h⟩ := exists_P g
  refine ⟨Equiv.prodCongr (Equiv.refl _) π.symm, fun p => s (π.symm p.2), fun u p => ?_⟩
  rw [smul_def, ofMat_apply, h, mul_signedPerm_transpose_apply]
  simp only [toMat_apply]
  rw [mul_comm]
  rfl

lemma norm_smul_le (g : W d) (u : Vec d) : ‖g • u‖ ≤ ‖u‖ := by
  obtain ⟨e, ε, h⟩ := smul_apply_signed g
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun p => ?_
  rw [h, Real.norm_eq_abs, abs_mul, abs_sg, one_mul, ← Real.norm_eq_abs]
  exact norm_le_pi_norm u (e p)

lemma norm_smulW (g : W d) (u : Vec d) : ‖g • u‖ = ‖u‖ :=
  le_antisymm (norm_smul_le g u) (by simpa using norm_smul_le g⁻¹ (g • u))

lemma smul_eye (g : W d) : g • (eye : Vec d) = ofMat (P g)ᵀ := by
  simp [smul_def, eye]

lemma one_le_norm_smul_eye_sub (g : W d) (hg : g ≠ 1) : 1 ≤ ‖g • (eye : Vec d) - eye‖ := by
  have hP : P g ≠ 1 := fun h => hg ((P_eq_one_iff g).1 h)
  obtain ⟨i, j, hij⟩ : ∃ i j, P g i j ≠ (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    by_contra hcon
    exact hP (Matrix.ext fun i j => not_not.1 fun h => hcon ⟨i, j, h⟩)
  obtain ⟨n, hn⟩ := P_int g i j
  set m : ℤ := if i = j then 1 else 0 with hm
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) i j = (m : ℝ) := by
    rw [Matrix.one_apply, hm]; split_ifs <;> simp
  have h1' : (1 : Matrix (Fin d) (Fin d) ℝ) j i = (m : ℝ) := by
    rw [← h1, Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
  have hnm : n - m ≠ 0 := by
    intro h
    apply hij
    rw [hn, h1, sub_eq_zero.1 h]
  have key : (g • (eye : Vec d) - eye : Vec d) (j, i) = ((n - m : ℤ) : ℝ) := by
    rw [Pi.sub_apply, smul_eye]
    simp only [eye, ofMat_apply, transpose_apply]
    rw [hn, h1']; push_cast; ring
  calc (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnm
    _ = ‖(g • (eye : Vec d) - eye : Vec d) (j, i)‖ := by rw [key, Real.norm_eq_abs]
    _ ≤ ‖g • (eye : Vec d) - eye‖ := norm_le_pi_norm _ _

/-- `W` acts freely near the identity. -/
lemma eq_one_of_smul_eq_of_near (g : W d) (N : Vec d) (hN : ‖N - eye‖ < 1 / 2)
    (h : g • N = N) : g = 1 := by
  by_contra hg
  have h1 := one_le_norm_smul_eye_sub g hg
  have : g • (eye : Vec d) - eye = g • (eye - N) + (N - eye) := by
    rw [smul_subW, h]; abel
  rw [this] at h1
  have h2 := norm_add_le (g • (eye - N)) (N - eye)
  rw [norm_smulW, norm_sub_rev] at h2
  linarith

lemma abs_le_one_of_orth (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1) (i j : Fin d) :
    |U i j| ≤ 1 := by
  have h := congrFun (congrFun hU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [transpose_apply] at h
  rw [abs_le_one_iff_mul_self_le_one, ← h]
  exact Finset.single_le_sum (f := fun k => U k j * U k j) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma eq_one_of_smul_eq_of_orth (g : W d) (u : Vec d) (hU : (toMat u)ᵀ * toMat u = 1)
    (h : g • u = u) : g = 1 := by
  have h' : toMat u * (P g)ᵀ = toMat u := by
    have := congrArg toMat h
    rwa [toMat_smulW] at this
  have h2 : (P g)ᵀ = 1 := by
    have := congrArg (fun M => (toMat u)ᵀ * M) h'
    simpa [← Matrix.mul_assoc, hU] using this
  rw [← P_eq_one_iff, ← transpose_transpose (P g), h2, transpose_one]

end PuseyRudolph.Model
