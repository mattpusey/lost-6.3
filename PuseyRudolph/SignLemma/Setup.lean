/-
Auxiliary material for page 2 of the paper ("Choosing the basis and the signs together"):
the map `F(U) = Π_U(A_U + B_U) - A_U`, its continuity, its values (symmetric with zero
diagonal) and its equivariance under signed permutation matrices.
-/
import PuseyRudolph.Defs
import PuseyRudolph.SignLemma.Proj

open Matrix Filter Topology

namespace PuseyRudolph
namespace SignLemmaAux

variable {d : ℕ}

/-- Sign vectors `s ∈ {-1, 1}^d`. -/
abbrev Sgn (d : ℕ) := Fin d → ℤˣ

/-- The real value of the `i`-th entry of a sign vector. -/
def sgnR (t : Fin d → ℤˣ) (i : Fin d) : ℝ := ((t i : ℤ) : ℝ)

lemma sgnR_mul_self (t : Fin d → ℤˣ) (i : Fin d) : sgnR t i * sgnR t i = 1 := by
  unfold sgnR
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The diagonal entries `(A_U)_{ii}` of `A_U = Uᵀ A U`. -/
def dg (A U : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ := (Uᵀ * A * U) i i

/-- The vector `D_U s`. -/
noncomputable def sv (A U : Matrix (Fin d) (Fin d) ℝ) (t : Sgn d) : Fin d → ℝ :=
  fun i => Real.sqrt (dg A U i) * sgnR t i

/-- The generator `D_U s sᵀ D_U` of `C_U`. -/
noncomputable def gen (A U : Matrix (Fin d) (Fin d) ℝ) (t : Sgn d) : Matrix (Fin d) (Fin d) ℝ :=
  vecMulVec (sv A U t) (sv A U t)

/-- The point `A_U + B_U` which is projected. -/
def tgt (A B U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Uᵀ * A * U + Uᵀ * B * U

/-- `Π_U(A_U + B_U)`. -/
noncomputable def projU (A B U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  proj (gen A U) (tgt A B U)

/-- The map `F(U) = Π_U(A_U + B_U) - A_U` of equation (5). -/
noncomputable def Fmap (A B U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  projU A B U - Uᵀ * A * U

/-! ### Continuity -/

lemma continuous_dg (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    Continuous fun U => dg A U i := by
  unfold dg
  exact ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_id).matrix_elem i i

lemma continuous_gen (A : Matrix (Fin d) (Fin d) ℝ) (t : Sgn d) :
    Continuous fun U => gen A U t := by
  refine continuous_matrix fun i j => ?_
  simp only [gen, vecMulVec_apply, sv]
  exact ((Real.continuous_sqrt.comp (continuous_dg A i)).mul continuous_const).mul
    ((Real.continuous_sqrt.comp (continuous_dg A j)).mul continuous_const)

lemma continuous_tgt (A B : Matrix (Fin d) (Fin d) ℝ) : Continuous fun U => tgt A B U := by
  unfold tgt
  exact ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_id).add
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

lemma continuous_Fmap (A B : Matrix (Fin d) (Fin d) ℝ) : Continuous (Fmap A B) := by
  unfold Fmap projU
  exact (continuous_proj (fun t => continuous_gen A t) (continuous_tgt A B)).sub
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

/-! ### Values: symmetric with zero diagonal -/

lemma transpose_eq_of_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  have h := hA.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

lemma dg_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (U : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : 0 ≤ dg A U i := by
  have h := hA.posSemidef.conjTranspose_mul_mul_same U
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.diag_nonneg

lemma sv_mul_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (U : Matrix (Fin d) (Fin d) ℝ)
    (t : Sgn d) (i : Fin d) : sv A U t i * sv A U t i = dg A U i := by
  have h1 := Real.mul_self_sqrt (dg_nonneg hA U i)
  have h2 := sgnR_mul_self t i
  simp only [sv]
  calc Real.sqrt (dg A U i) * sgnR t i * (Real.sqrt (dg A U i) * sgnR t i)
      = (Real.sqrt (dg A U i) * Real.sqrt (dg A U i)) * (sgnR t i * sgnR t i) := by ring
    _ = dg A U i := by rw [h1, h2, mul_one]

lemma gen_apply_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (U : Matrix (Fin d) (Fin d) ℝ) (t : Sgn d) (i : Fin d) : gen A U t i i = dg A U i := by
  simp only [gen, vecMulVec_apply]
  exact sv_mul_self hA U t i

lemma gen_apply_comm (A U : Matrix (Fin d) (Fin d) ℝ) (t : Sgn d) (i j : Fin d) :
    gen A U t j i = gen A U t i j := by
  simp only [gen, vecMulVec_apply, mul_comm]

lemma sum_smul_gen_apply_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (U : Matrix (Fin d) (Fin d) ℝ) {c : Sgn d → ℝ} (hc : c ∈ simplex (Sgn d)) (i : Fin d) :
    (∑ t, c t • gen A U t) i i = dg A U i := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gen_apply_self hA,
    ← Finset.sum_mul, hc.2, one_mul]

lemma sum_smul_gen_apply_comm (A U : Matrix (Fin d) (Fin d) ℝ) (c : Sgn d → ℝ) (i j : Fin d) :
    (∑ t, c t • gen A U t) j i = (∑ t, c t • gen A U t) i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gen_apply_comm]

lemma conjA_apply_comm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : (Uᵀ * A * U) j i = (Uᵀ * A * U) i j := by
  have h : (Uᵀ * A * U)ᵀ = Uᵀ * A * U := by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_eq_of_posDef hA,
      Matrix.mul_assoc]
  rw [← h, transpose_apply, h]

lemma Fmap_apply_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (B U : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Fmap A B U i i = 0 := by
  obtain ⟨c, hc, he⟩ := (proj_spec (gen A U) (tgt A B U)).1
  simp only [Fmap, projU, Matrix.sub_apply]
  rw [he, sum_smul_gen_apply_self hA U hc]
  simp [dg]

lemma Fmap_isSymm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (B U : Matrix (Fin d) (Fin d) ℝ) : (Fmap A B U).IsSymm := by
  obtain ⟨c, hc, he⟩ := (proj_spec (gen A U) (tgt A B U)).1
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [Fmap, projU, Matrix.sub_apply]
  rw [he, sum_smul_gen_apply_comm, conjA_apply_comm hA]

/-! ### Equivariance under signed permutation matrices -/

lemma signedPerm_apply (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (k j : Fin d) :
    signedPerm π s k j = if π j = k then sgnR s j else 0 := rfl

lemma conj_signedPerm_apply (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ((signedPerm π s)ᵀ * M * signedPerm π s) i j = sgnR s i * sgnR s j * M (π i) (π j) := by
  simp only [Matrix.mul_apply, transpose_apply, signedPerm_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero]
  ring

lemma conj_mul (U P M : Matrix (Fin d) (Fin d) ℝ) :
    (U * P)ᵀ * M * (U * P) = Pᵀ * (Uᵀ * M * U) * P := by
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

lemma conj_sub (P X Y : Matrix (Fin d) (Fin d) ℝ) :
    Pᵀ * (X - Y) * P = Pᵀ * X * P - Pᵀ * Y * P := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

lemma conj_add (P X Y : Matrix (Fin d) (Fin d) ℝ) :
    Pᵀ * (X + Y) * P = Pᵀ * X * P + Pᵀ * Y * P := by
  rw [Matrix.mul_add, Matrix.add_mul]

lemma conj_sum_smul {ι : Type*} [Fintype ι] (P : Matrix (Fin d) (Fin d) ℝ) (c : ι → ℝ)
    (G : ι → Matrix (Fin d) (Fin d) ℝ) :
    Pᵀ * (∑ t, c t • G t) * P = ∑ t, c t • (Pᵀ * G t * P) := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma finner_conj_signedPerm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (X Y : Matrix (Fin d) (Fin d) ℝ) :
    finner ((signedPerm π s)ᵀ * X * signedPerm π s) ((signedPerm π s)ᵀ * Y * signedPerm π s) =
      finner X Y := by
  unfold finner
  simp only [conj_signedPerm_apply]
  have h : ∀ i j, sgnR s i * sgnR s j * X (π i) (π j) * (sgnR s i * sgnR s j * Y (π i) (π j)) =
      X (π i) (π j) * Y (π i) (π j) := by
    intro i j
    have h1 := sgnR_mul_self s i
    have h2 := sgnR_mul_self s j
    calc _ = (sgnR s i * sgnR s i) * (sgnR s j * sgnR s j) * (X (π i) (π j) * Y (π i) (π j)) := by
          ring
      _ = _ := by rw [h1, h2]; ring
  simp only [h]
  rw [Equiv.sum_comp π (fun i => ∑ j, X i (π j) * Y i (π j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp π (fun j => X i j * Y i j)

lemma dg_mul_signedPerm (A U : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) (i : Fin d) : dg A (U * signedPerm π s) i = dg A U (π i) := by
  unfold dg
  rw [conj_mul, conj_signedPerm_apply, sgnR_mul_self, one_mul]

/-- The bijection of sign vectors induced by a signed permutation. -/
def sgnEquiv (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) : Sgn d ≃ Sgn d where
  toFun t i := s i * t (π i)
  invFun t k := s (π.symm k) * t (π.symm k)
  left_inv t := by
    funext k
    simp only [Equiv.apply_symm_apply, ← mul_assoc, Int.units_mul_self, one_mul]
  right_inv t := by
    funext i
    simp only [Equiv.symm_apply_apply, ← mul_assoc, Int.units_mul_self, one_mul]

lemma sgnR_sgnEquiv (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (t : Sgn d) (i : Fin d) :
    sgnR (sgnEquiv π s t) i = sgnR s i * sgnR t (π i) := by
  simp [sgnR, sgnEquiv]

lemma gen_mul_signedPerm (A U : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) (t : Sgn d) :
    gen A (U * signedPerm π s) (sgnEquiv π s t) =
      (signedPerm π s)ᵀ * gen A U t * signedPerm π s := by
  ext i j
  rw [conj_signedPerm_apply]
  simp only [gen, vecMulVec_apply, sv, sgnR_sgnEquiv, dg_mul_signedPerm]
  ring

lemma tgt_mul_signedPerm (A B U : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) :
    tgt A B (U * signedPerm π s) = (signedPerm π s)ᵀ * tgt A B U * signedPerm π s := by
  unfold tgt
  rw [conj_mul, conj_mul, conj_add]

lemma projU_mul_signedPerm (A B U : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) :
    projU A B (U * signedPerm π s) = (signedPerm π s)ᵀ * projU A B U * signedPerm π s := by
  set P := signedPerm π s with hPdef
  set e := sgnEquiv π s with hedef
  have hspec := proj_spec (gen A U) (tgt A B U)
  obtain ⟨c, hc, he⟩ := hspec.1
  unfold projU
  apply proj_eq_of_isProj
  refine ⟨⟨fun t => c (e.symm t), ⟨fun t => hc.1 _, ?_⟩, ?_⟩, fun t => ?_⟩
  · rw [Equiv.sum_comp e.symm c]
    exact hc.2
  · rw [he, conj_sum_smul]
    rw [← Equiv.sum_comp e (fun t => c (e.symm t) • gen A (U * P) t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Equiv.symm_apply_apply, hPdef, hedef, gen_mul_signedPerm]
  · have hg : gen A (U * P) t = Pᵀ * gen A U (e.symm t) * P := by
      rw [← gen_mul_signedPerm, ← hedef, Equiv.apply_symm_apply]
    rw [hg, tgt_mul_signedPerm, ← hPdef, ← conj_sub, ← conj_sub, hPdef,
      finner_conj_signedPerm]
    exact hspec.2 _

lemma Fmap_mul_signedPerm (A B U : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (s : Fin d → ℤˣ) :
    Fmap A B (U * signedPerm π s) = (signedPerm π s)ᵀ * Fmap A B U * signedPerm π s := by
  unfold Fmap
  rw [projU_mul_signedPerm, conj_mul, conj_sub]

end SignLemmaAux
end PuseyRudolph
