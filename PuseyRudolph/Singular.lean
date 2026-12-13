/-
Page 3 of the paper, "Singular states": the limiting argument from positive definite states
to arbitrary density operators.
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- **Singular states.** If every pair of positive definite states has an unbiased pair of
decompositions with at most `M` and `N` terms, then so does every pair of density operators. -/
theorem hasUnbiasedPair_of_forall_posDef (M N : ℕ)
    (h : ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ, ρ.PosDef → ρ.trace = 1 → σ.PosDef → σ.trace = 1 →
      HasUnbiasedPair ρ σ M N)
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    HasUnbiasedPair ρ σ M N := by
  sorry

end PuseyRudolph
