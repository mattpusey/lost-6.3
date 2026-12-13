/-
Page 5 of the paper: "A counterexample to simultaneous minimality".
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

/-- `ρ = (P + e₃e₃^*)/3` on `ℂ^4` (indices `0,1,2,3` for `e₁,…,e₄`). -/
noncomputable def rhoEx : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1/3, 1/3, 1/3, 0]

/-- `σ = (P + e₄e₄^*)/3` on `ℂ^4`. -/
noncomputable def sigmaEx : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1/3, 1/3, 0, 1/3]

theorem rhoEx_isDensity : IsDensity rhoEx := by
  sorry

theorem sigmaEx_isDensity : IsDensity sigmaEx := by
  sorry

theorem rhoEx_sigmaEx_commute : Commute rhoEx sigmaEx := by
  sorry

theorem rank_rhoEx : rhoEx.rank = 3 := by
  sorry

theorem rank_sigmaEx : sigmaEx.rank = 3 := by
  sorry

theorem overlap_rhoEx_sigmaEx : overlap rhoEx sigmaEx = 2 / 9 := by
  sorry

/-- Any ensemble has at least `rank ρ` terms. -/
theorem IsEnsemble.rank_le_card {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (h : IsEnsemble ρ p ψ) : ρ.rank ≤ Fintype.card ι := by
  sorry

/-- **Why three terms on each side are impossible.** -/
theorem not_isUnbiasedPair_three_three
    (p : Fin 3 → ℝ) (ψ : Fin 3 → Fin 4 → ℂ) (q : Fin 3 → ℝ) (φ : Fin 3 → Fin 4 → ℂ) :
    ¬ IsUnbiasedPair rhoEx sigmaEx p ψ q φ := by
  sorry

/-- **Three terms and four terms suffice.** -/
theorem exists_isUnbiasedPair_three_four :
    ∃ (p : Fin 3 → ℝ) (ψ : Fin 3 → Fin 4 → ℂ) (q : Fin 4 → ℝ) (φ : Fin 4 → Fin 4 → ℂ),
      IsUnbiasedPair rhoEx sigmaEx p ψ q φ := by
  sorry

/-- **Proposition (page 5).** Every unbiased pair of decompositions of the two commuting
rank-three states `rhoEx`, `sigmaEx` has at least seven terms in total (and seven suffice by
`exists_isUnbiasedPair_three_four`), although `rank ρ + rank σ = 6`. -/
theorem seven_le_of_isUnbiasedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (ψ : ι → Fin 4 → ℂ) (q : κ → ℝ) (φ : κ → Fin 4 → ℂ)
    (h : IsUnbiasedPair rhoEx sigmaEx p ψ q φ) :
    7 ≤ Fintype.card ι + Fintype.card κ := by
  sorry

end PuseyRudolph
