/-
Page 3 of the paper: "Completing the second ensemble" (balanced pairs and rotations).
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- **Page 3.** From the real-overlap structure (3) one obtains an unbiased pair of
decompositions, with at most `2d - 2` terms in the second ensemble (for `d ≥ 2`). -/
theorem hasUnbiasedPair_of_realOverlapStructure
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (M : ℕ)
    (h : HasRealOverlapStructure ρ σ M) :
    HasUnbiasedPair ρ σ M (boundRight d) := by
  sorry

end PuseyRudolph
