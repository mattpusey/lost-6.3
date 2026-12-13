/-
The target space `V = Sym × E` (symmetric matrices × symmetric zero-diagonal matrices), realised
as a submodule of `Vec d × Vec d`, with the conjugation representation `X ↦ P X Pᵀ` of `W`.
-/
import PuseyRudolph.Topology.Model.Action

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-- Erase the diagonal of a matrix. -/
def offM (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = j then 0 else A i j

@[simp] lemma offM_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    offM A i j = if i = j then 0 else A i j := rfl

lemma offM_add (A B : Matrix (Fin d) (Fin d) ℝ) : offM (A + B) = offM A + offM B := by
  ext i j; simp only [offM_apply, Matrix.add_apply]; split_ifs <;> simp

lemma offM_sub (A B : Matrix (Fin d) (Fin d) ℝ) : offM (A - B) = offM A - offM B := by
  ext i j; simp only [offM_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma offM_conj (g : W d) (A : Matrix (Fin d) (Fin d) ℝ) :
    offM (P g * A * (P g)ᵀ) = P g * offM A * (P g)ᵀ := by
  obtain ⟨π, s, h⟩ := exists_P g
  rw [h]
  ext i j
  rw [offM_apply, conj_signedPerm_apply, conj_signedPerm_apply, offM_apply]
  by_cases hij : i = j
  · simp [hij]
  · have : π.symm i ≠ π.symm j := fun h' => hij (π.symm.injective h')
    simp [hij, this]

lemma continuous_offM : Continuous (offM (d := d)) := by
  refine continuous_matrix fun i j => ?_
  simp only [offM_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_id.matrix_elem i j

/-! ### Conjugation on `Vec d` -/

/-- Conjugation `X ↦ P X Pᵀ` on `Vec d`. -/
def conjL (g : W d) : Vec d →ₗ[ℝ] Vec d where
  toFun a := ofMat (P g * toMat a * (P g)ᵀ)
  map_add' a b := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by simp

lemma conjL_apply (g : W d) (a : Vec d) : conjL g a = ofMat (P g * toMat a * (P g)ᵀ) := rfl

lemma conjL_apply_signed (g : W d) {π : Equiv.Perm (Fin d)} {s : Fin d → ℤˣ}
    (h : P g = signedPerm π s) (a : Vec d) (i j : Fin d) :
    conjL g a (i, j) = sg (s (π.symm i)) * sg (s (π.symm j)) * a (π.symm i, π.symm j) := by
  rw [conjL_apply, ofMat_apply, h, conj_signedPerm_apply]
  rfl

lemma conjL_mul (g h : W d) (a : Vec d) : conjL (g * h) a = conjL g (conjL h a) := by
  simp only [conjL_apply, toMat_ofMat, P_mul, transpose_mul, Matrix.mul_assoc]

lemma conjL_one (a : Vec d) : conjL 1 a = a := by
  simp [conjL_apply, P_one]

lemma conjL_inv_conjL (g : W d) (a : Vec d) : conjL g⁻¹ (conjL g a) = a := by
  rw [← conjL_mul, inv_mul_cancel, conjL_one]

lemma continuous_conjL (g : W d) : Continuous (conjL g) :=
  continuous_ofMat.comp ((continuous_const.matrix_mul continuous_toMat).matrix_mul
    continuous_const)

/-! ### The target space -/

/-- `V = Sym × E` inside `Vec d × Vec d`. -/
def Sd (d : ℕ) : Submodule ℝ (Vec d × Vec d) where
  carrier := {x | (∀ i j, x.1 (j, i) = x.1 (i, j)) ∧ (∀ i j, x.2 (j, i) = x.2 (i, j)) ∧
    ∀ i, x.2 (i, i) = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
    · simp [hx1 i j, hy1 i j]
    · simp [hx2 i j, hy2 i j]
    · simp [hx3 i, hy3 i]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
    · simp [hx1 i j]
    · simp [hx2 i j]
    · simp [hx3 i]

/-- The target space. -/
abbrev V (d : ℕ) := ↥(Sd d)

lemma mem_Sd {x : Vec d × Vec d} : x ∈ Sd d ↔ (∀ i j, x.1 (j, i) = x.1 (i, j)) ∧
    (∀ i j, x.2 (j, i) = x.2 (i, j)) ∧ ∀ i, x.2 (i, i) = 0 := Iff.rfl

lemma conj_mem_Sd (g : W d) {x : Vec d × Vec d} (hx : x ∈ Sd d) :
    (conjL g x.1, conjL g x.2) ∈ Sd d := by
  obtain ⟨π, s, h⟩ := exists_P g
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [conjL_apply_signed g h, hx1]; ring
  · simp only [conjL_apply_signed g h, hx2]; ring
  · simp only [conjL_apply_signed g h, hx3]; ring

/-- The linear map of `g` on `V`. -/
def rhoLin (g : W d) : V d →ₗ[ℝ] V d :=
  ((conjL g).prodMap (conjL g)).restrict (p := Sd d) (q := Sd d)
    (fun _ hx => conj_mem_Sd g hx)

@[simp] lemma coe_rhoLin (g : W d) (x : V d) :
    ((rhoLin g x : V d) : Vec d × Vec d) = (conjL g (x : Vec d × Vec d).1,
      conjL g (x : Vec d × Vec d).2) := rfl

/-- The conjugation representation of `W` on `V`. -/
def rho (d : ℕ) : Representation ℝ (W d) (V d) where
  toFun := rhoLin
  map_one' := LinearMap.ext fun _ => Subtype.ext (Prod.ext (conjL_one _) (conjL_one _))
  map_mul' g h := LinearMap.ext fun _ => Subtype.ext (Prod.ext (conjL_mul g h _) (conjL_mul g h _))

@[simp] lemma coe_rho (g : W d) (x : V d) :
    ((rho d g x : V d) : Vec d × Vec d) = (conjL g (x : Vec d × Vec d).1,
      conjL g (x : Vec d × Vec d).2) := rfl

lemma continuous_rho (g : W d) : Continuous (rho d g) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_conjL g).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_conjL g).comp (continuous_snd.comp continuous_subtype_val))

/-! ### Projection onto `E` -/

/-- Symmetrise and erase the diagonal. -/
noncomputable def projE : Vec d →ₗ[ℝ] Vec d where
  toFun a := fun p => if p.1 = p.2 then 0 else (a p + a (p.2, p.1)) / 2
  map_add' a b := by
    funext p; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c a := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma projE_apply (a : Vec d) (i j : Fin d) :
    projE a (i, j) = if i = j then 0 else (a (i, j) + a (j, i)) / 2 := rfl

lemma projE_symm (a : Vec d) (i j : Fin d) : projE a (j, i) = projE a (i, j) := by
  simp only [projE_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h, add_comm]

lemma projE_diag (a : Vec d) (i : Fin d) : projE a (i, i) = 0 := by
  simp [projE_apply]

lemma projE_of_mem (a : Vec d) (h1 : ∀ i j, a (j, i) = a (i, j)) (h2 : ∀ i, a (i, i) = 0) :
    projE a = a := by
  funext ⟨i, j⟩
  rw [projE_apply]
  by_cases h : i = j
  · subst h; simp [h2]
  · simp [h, h1 i j]

lemma projE_conjL (g : W d) (a : Vec d) : projE (conjL g a) = conjL g (projE a) := by
  obtain ⟨π, s, h⟩ := exists_P g
  funext ⟨i, j⟩
  rw [projE_apply, conjL_apply_signed g h, conjL_apply_signed g h, conjL_apply_signed g h,
    projE_apply]
  by_cases hij : i = j
  · simp [hij]
  · have : π.symm i ≠ π.symm j := fun h' => hij (π.symm.injective h')
    simp only [hij, this, ite_false]
    ring

lemma continuous_projE : Continuous (projE (d := d)) :=
  LinearMap.continuous_of_finiteDimensional _

end PuseyRudolph.Model
