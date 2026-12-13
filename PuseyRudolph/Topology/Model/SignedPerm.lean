/-
The group `W` of signed permutation matrices, the space `Vec d = ℝ^(Fin d × Fin d)` of matrices
written as functions on pairs, and the action `g • M = M Pᵀ` of `W` on it.
-/
import PuseyRudolph.Defs

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-! ### Signed permutation matrices -/

/-- A unit of `ℤ` viewed as a real number. -/
abbrev sg (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

lemma sg_mul_self (u : ℤˣ) : sg u * sg u = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [sg, h]

lemma abs_sg (u : ℤˣ) : |sg u| = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [sg, h]

lemma signedPerm_apply (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (i j : Fin d) :
    signedPerm π s i j = if π j = i then sg (s j) else 0 := rfl

lemma signedPerm_mul_apply (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) (i j : Fin d) :
    (signedPerm π s * A) i j = sg (s (π.symm i)) * A (π.symm i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm i)]
  · simp [signedPerm_apply]
  · intro k _ hk
    have : π k ≠ i := fun h => hk (by rw [← h]; simp)
    simp [signedPerm_apply, this]
  · simp

lemma mul_signedPerm_transpose_apply (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) (i j : Fin d) :
    (A * (signedPerm π s)ᵀ) i j = A i (π.symm j) * sg (s (π.symm j)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm j)]
  · simp [signedPerm_apply]
  · intro k _ hk
    have : π k ≠ j := fun h => hk (by rw [← h]; simp)
    simp [signedPerm_apply, this]
  · simp

lemma conj_signedPerm_apply (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) (i j : Fin d) :
    (signedPerm π s * A * (signedPerm π s)ᵀ) i j =
      sg (s (π.symm i)) * sg (s (π.symm j)) * A (π.symm i) (π.symm j) := by
  rw [mul_signedPerm_transpose_apply, signedPerm_mul_apply]
  ring

lemma signedPerm_mul_transpose (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    signedPerm π s * (signedPerm π s)ᵀ = 1 := by
  ext i j
  rw [mul_signedPerm_transpose_apply, signedPerm_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [sg_mul_self]
  · simp [h, Ne.symm h]

lemma signedPerm_transpose_mul (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    (signedPerm π s)ᵀ * signedPerm π s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π i)]
  · simp only [transpose_apply, signedPerm_apply, ite_true]
    by_cases h : i = j
    · subst h; simp [sg_mul_self]
    · have : π j ≠ π i := fun h' => h (π.injective h').symm
      simp [this, h]
  · intro k _ hk
    simp [transpose_apply, signedPerm_apply, Ne.symm hk]
  · simp

lemma signedPerm_one : signedPerm (1 : Equiv.Perm (Fin d)) 1 = 1 := by
  ext i j
  simp [signedPerm_apply, Matrix.one_apply, eq_comm, sg]

lemma signedPerm_mul (π π' : Equiv.Perm (Fin d)) (s s' : Fin d → ℤˣ) :
    signedPerm π s * signedPerm π' s' = signedPerm (π * π') (fun j => s (π' j) * s' j) := by
  ext i j
  rw [signedPerm_mul_apply, signedPerm_apply, signedPerm_apply]
  simp only [Equiv.Perm.mul_apply]
  by_cases h : π' j = π.symm i
  · have h' : π (π' j) = i := by rw [h]; simp
    simp [h, sg]
  · have h' : π (π' j) ≠ i := fun h' => h (by rw [← h']; simp)
    simp [h, h']

lemma signedPerm_transpose (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    (signedPerm π s)ᵀ = signedPerm π⁻¹ (fun j => s (π⁻¹ j)) := by
  ext i j
  simp only [transpose_apply, signedPerm_apply]
  by_cases h : π i = j
  · subst h; simp
  · have : π.symm j ≠ i := fun h' => h (by rw [← h']; simp)
    simp [h, this]

/-! ### The group `W` -/

/-- The signed permutation matrix as a unit. -/
def spUnit (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) : (Matrix (Fin d) (Fin d) ℝ)ˣ where
  val := signedPerm π s
  inv := (signedPerm π s)ᵀ
  val_inv := signedPerm_mul_transpose π s
  inv_val := signedPerm_transpose_mul π s

/-- The group of signed permutation matrices. -/
def W (d : ℕ) : Subgroup (Matrix (Fin d) (Fin d) ℝ)ˣ where
  carrier := Set.range (fun p : Equiv.Perm (Fin d) × (Fin d → ℤˣ) => spUnit p.1 p.2)
  mul_mem' := by
    rintro _ _ ⟨⟨π, s⟩, rfl⟩ ⟨⟨π', s'⟩, rfl⟩
    exact ⟨⟨π * π', fun j => s (π' j) * s' j⟩, Units.ext (signedPerm_mul π π' s s').symm⟩
  one_mem' := ⟨⟨1, 1⟩, Units.ext signedPerm_one⟩
  inv_mem' := by
    rintro _ ⟨⟨π, s⟩, rfl⟩
    exact ⟨⟨π⁻¹, fun j => s (π⁻¹ j)⟩, Units.ext (signedPerm_transpose π s).symm⟩

instance : Finite (W d) :=
  Finite.of_surjective (fun p : Equiv.Perm (Fin d) × (Fin d → ℤˣ) =>
      (⟨spUnit p.1 p.2, p, rfl⟩ : W d))
    (by rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩)

noncomputable instance : Fintype (W d) := Fintype.ofFinite _

/-- The matrix of an element of `W`. -/
def P (g : W d) : Matrix (Fin d) (Fin d) ℝ :=
  ((g : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ)

lemma P_mul (g h : W d) : P (g * h) = P g * P h := rfl


lemma P_one : P (1 : W d) = 1 := rfl

lemma exists_P (g : W d) : ∃ π s, P g = signedPerm π s := by
  obtain ⟨_, ⟨π, s⟩, rfl⟩ := g
  exact ⟨π, s, rfl⟩

lemma P_mul_transpose (g : W d) : P g * (P g)ᵀ = 1 := by
  obtain ⟨π, s, h⟩ := exists_P g
  rw [h, signedPerm_mul_transpose]

lemma P_transpose_mul (g : W d) : (P g)ᵀ * P g = 1 := by
  obtain ⟨π, s, h⟩ := exists_P g
  rw [h, signedPerm_transpose_mul]

lemma P_inv (g : W d) : P g⁻¹ = (P g)ᵀ :=
  Units.inv_eq_of_mul_eq_one_right (P_mul_transpose g)

lemma P_injective : Function.Injective (P (d := d)) := fun _ _ hgh =>
  Subtype.ext (Units.ext hgh)

lemma P_eq_one_iff (g : W d) : P g = 1 ↔ g = 1 :=
  ⟨fun h => P_injective (h.trans P_one.symm), fun h => h ▸ P_one⟩

/-- Every signed permutation matrix comes from `W`. -/
def ofSP (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) : W d := ⟨spUnit π s, (π, s), rfl⟩

@[simp] lemma P_ofSP (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    P (ofSP π s) = signedPerm π s := rfl

lemma P_int (g : W d) (i j : Fin d) : ∃ n : ℤ, P g i j = n := by
  obtain ⟨π, s, h⟩ := exists_P g
  rw [h, signedPerm_apply]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

end PuseyRudolph.Model
