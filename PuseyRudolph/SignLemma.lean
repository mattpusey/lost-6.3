/-
Page 2 of the paper: "Choosing the basis and the signs together".
-/
import PuseyRudolph.Defs
import PuseyRudolph.SignLemma.Proj
import PuseyRudolph.SignLemma.Setup
import PuseyRudolph.SignLemma.Caratheodory

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

namespace SignLemmaAux

lemma finner_eq_trace (M N : Matrix (Fin d) (Fin d) ℝ) : finner M N = (M * Nᵀ).trace := by
  simp [finner, Matrix.trace, Matrix.mul_apply]

lemma dotProduct_mulVec_eq_finner (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ M *ᵥ v = finner M (vecMulVec v v) := by
  simp only [dotProduct, mulVec, finner, vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma vecMulVec_mulVec_self (U : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    vecMulVec (U *ᵥ v) (U *ᵥ v) = U * vecMulVec v v * Uᵀ := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

lemma quadForm_mulVec (U M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (U *ᵥ v) ⬝ᵥ M *ᵥ (U *ᵥ v) = v ⬝ᵥ (Uᵀ * M * U) *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

lemma finner_conj_eq_trace {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (B U : Matrix (Fin d) (Fin d) ℝ) (hUU : U * Uᵀ = 1) :
    finner (Uᵀ * B * U) (Uᵀ * A * U) = (A * B).trace := by
  have hsymm : (Uᵀ * A * U)ᵀ = Uᵀ * A * U := by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_eq_of_posDef hA,
      Matrix.mul_assoc]
  rw [finner_eq_trace, hsymm]
  calc (Uᵀ * B * U * (Uᵀ * A * U)).trace = (Uᵀ * (B * A * U)).trace := by
        congr 1
        calc Uᵀ * B * U * (Uᵀ * A * U) = Uᵀ * B * (U * Uᵀ) * A * U := by
              simp only [Matrix.mul_assoc]
          _ = Uᵀ * (B * A * U) := by
              rw [hUU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    _ = (B * A * U * Uᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (B * A).trace := by rw [Matrix.mul_assoc (B * A), hUU, Matrix.mul_one]
    _ = (A * B).trace := Matrix.trace_mul_comm _ _

end SignLemmaAux

open SignLemmaAux in
/-- **Lemma (page 2), equation (4).** Assuming the orthogonal-group zero theorem in dimension
`d`: for real positive definite `A` and real symmetric `B` there are an orthogonal `U`
(whose columns are the basis `u_j`) and a finitely supported random vector `z` (outcomes
`z k` with probabilities `w k`), with at most `1 + (d choose 2)` outcomes, such that
`E z zᵀ = A`, `zᵀ B z = tr(AB)` pointwise and `(u_jᵀ z)^2 = u_jᵀ A u_j` pointwise. -/
theorem sign_lemma (hd : OrthogonalZeroProperty d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.IsSymm) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (w : Fin m → ℝ) (z : Fin m → Fin d → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ m ≤ boundLeft d ∧
      (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧
      ∑ k, w k • vecMulVec (z k) (z k) = A ∧
      (∀ k, z k ⬝ᵥ B *ᵥ z k = (A * B).trace) ∧
      (∀ k j, ((Uᵀ *ᵥ z k) j) ^ 2 = (Uᵀ * A * U) j j) := by
  classical
  -- The symmetry of `B` is not needed: `tr(AB)` only uses the symmetry of `A`.
  have _ := hB
  -- The orthogonal-group zero theorem applied to `F(U) = Π_U(A_U + B_U) - A_U`.
  obtain ⟨U, hU, hFU⟩ := hd (Fmap A B) (continuous_Fmap A B).continuousOn
    (fun U _ => ⟨Fmap_isSymm hA B U, Fmap_apply_self hA B U⟩)
    (fun U _ π s => Fmap_mul_signedPerm A B U π s)
  have hproj : projU A B U = Uᵀ * A * U := sub_eq_zero.mp hFU
  have hspec : IsProj (gen A U) (tgt A B U) (Uᵀ * A * U) :=
    hproj ▸ proj_spec (gen A U) (tgt A B U)
  obtain ⟨c, hc, hAc⟩ := hspec.1
  have htgt : tgt A B U - Uᵀ * A * U = Uᵀ * B * U := by
    simp only [tgt, add_sub_cancel_left]
  -- The variational inequality (6) is an equality on every generator of positive weight.
  have hsupp : ∀ t, 0 < c t →
      finner (Uᵀ * B * U) (gen A U t) = finner (Uᵀ * B * U) (Uᵀ * A * U) := by
    have hle : ∀ t, c t * finner (Uᵀ * B * U) (gen A U t - Uᵀ * A * U) ≤ 0 := fun t =>
      mul_nonpos_of_nonneg_of_nonpos (hc.1 t) (htgt ▸ hspec.2 t)
    have hsum0 : ∑ t, c t * finner (Uᵀ * B * U) (gen A U t - Uᵀ * A * U) = 0 := by
      rw [← finner_sum_smul_sub hc, ← hAc, sub_self]
      simp [finner]
    have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun t _ => hle t)).mp hsum0
    intro t ht
    have h1 := hall t (Finset.mem_univ t)
    rw [finner_sub_right] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left ht.ne'
    linarith
  -- Carathéodory: at most `1 + (d choose 2)` generators are needed.
  obtain ⟨m, w, τ, hm, hw, hw1, hτ, hwsum⟩ := caratheodory_reduce (gen A U) (dg A U)
    (fun t i j => gen_apply_comm A U t i j) (fun t i => gen_apply_self hA U t i) c hc
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hUU' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  refine ⟨U, m, w, fun k => U *ᵥ sv A U (τ k), hU, ?_, hw, hw1, ?_, ?_, ?_⟩
  · unfold boundLeft
    exact hm
  · simp only [vecMulVec_mulVec_self]
    have h1 : ∑ k, w k • (U * vecMulVec (sv A U (τ k)) (sv A U (τ k)) * Uᵀ) =
        U * (∑ k, w k • gen A U (τ k)) * Uᵀ := by
      simp only [gen, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, hwsum, ← hAc]
    calc U * (Uᵀ * A * U) * Uᵀ = (U * Uᵀ) * A * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  · intro k
    rw [quadForm_mulVec, dotProduct_mulVec_eq_finner]
    change finner (Uᵀ * B * U) (gen A U (τ k)) = (A * B).trace
    rw [hsupp (τ k) (hτ k), finner_conj_eq_trace hA B U hUU]
  · intro k j
    rw [mulVec_mulVec, hUU', one_mulVec, sq]
    exact sv_mul_self hA U (τ k) j

end PuseyRudolph
