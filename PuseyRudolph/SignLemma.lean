/-
Page 2 of the paper: "Choosing the basis and the signs together".
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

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
  sorry

end PuseyRudolph
