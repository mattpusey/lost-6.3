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

/-- **Page 1, equation (3).** For positive definite states, the sign lemma yields an ensemble
for `ρ` and columns `w_j` with `∑ w_j w_j^* = σ` all of whose overlaps are real with a fixed
square. -/
theorem hasRealOverlapStructure_of_posDef (hs : SignLemmaStatement d)
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosDef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosDef) (hσ1 : σ.trace = 1) :
    HasRealOverlapStructure ρ σ (boundLeft d) := by
  sorry

end PuseyRudolph
