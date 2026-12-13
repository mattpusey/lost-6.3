/-
The operational consequence (page 1 "Consequence" and page 3 "the operational bound").
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- The trace distance between the pure states `ψ` and `φ` (unit vectors),
`√(1 - |ψ^* φ|^2)`. -/
noncomputable def pureTraceDist (ψ φ : Fin d → ℂ) : ℝ :=
  Real.sqrt (1 - Complex.normSq (star ψ ⬝ᵥ φ))

/-- The average trace distance between independently sampled members of two pure-state
ensembles. -/
noncomputable def avgPureTraceDist {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (ψ : ι → Fin d → ℂ) (q : κ → ℝ) (φ : κ → Fin d → ℂ) : ℝ :=
  ∑ i, ∑ j, p i * q j * pureTraceDist (ψ i) (φ j)

/-- The independent average of `|ψ_i^* φ_j|^2` is `tr(ρσ)`. -/
theorem avg_normSq_eq_overlap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hρ : IsEnsemble ρ p ψ) (hσ : IsEnsemble σ q φ) :
    ∑ i, ∑ j, p i * q j * Complex.normSq (star (ψ i) ⬝ᵥ φ j) = overlap ρ σ := by
  sorry

/-- **Jensen bound.** For any pure-state ensembles of `ρ` and `σ`, the average trace distance
is at most `√(1 - tr(ρσ))`. -/
theorem avgPureTraceDist_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hρ : IsEnsemble ρ p ψ) (hσ : IsEnsemble σ q φ) :
    avgPureTraceDist p ψ q φ ≤ Real.sqrt (1 - overlap ρ σ) := by
  sorry

/-- An unbiased pair attains the bound. -/
theorem avgPureTraceDist_eq_of_isUnbiasedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (h : IsUnbiasedPair ρ σ p ψ q φ) :
    avgPureTraceDist p ψ q φ = Real.sqrt (1 - overlap ρ σ) := by
  sorry

end PuseyRudolph
