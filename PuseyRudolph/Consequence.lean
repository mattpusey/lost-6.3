/-
The operational consequence of the main theorem (page 1, "Consequence"):
the maximum average trace distance and the optimal equal-prior success probability with
independently sampled preparation labels.
-/
import PuseyRudolph.Main
import PuseyRudolph.Operational.TraceDistance

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- **Consequence.** Over all pairs of (possibly mixed) ensembles for `ρ` and `σ`, the maximum
average trace distance between independently sampled members is `√(1 - tr(ρσ))`. -/
theorem isGreatest_avgTraceDist (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    IsGreatest (avgTraceDistValues ρ σ) (Real.sqrt (1 - overlap ρ σ)) :=
  isGreatest_avgTraceDistValues (hasUnbiasedPair ρ σ hρ hσ)

/-- **Consequence.** The optimal average equal-prior success probability is
`(1 + √(1 - tr(ρσ))) / 2`. -/
theorem isGreatest_avgOptSuccess (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    IsGreatest (avgOptSuccessValues ρ σ) ((1 + Real.sqrt (1 - overlap ρ σ)) / 2) :=
  isGreatest_avgOptSuccessValues (hasUnbiasedPair ρ σ hρ hσ)

end PuseyRudolph
