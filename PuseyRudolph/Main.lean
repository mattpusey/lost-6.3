/-
Assembly of the main theorem of `pusey-rudolph-proof.tex` (proof due to 6.3 Astra):
"Unbiased decompositions in every dimension".
-/
import PuseyRudolph.SignLemma
import PuseyRudolph.RealOverlap
import PuseyRudolph.SecondEnsemble
import PuseyRudolph.Singular
import PuseyRudolph.Topology.Model

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- The main theorem in dimension `d`, assuming the orthogonal-group zero theorem in
dimension `d`. -/
theorem hasUnbiasedPair_of_orthogonalZeroProperty (hd : OrthogonalZeroProperty d)
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    HasUnbiasedPair ρ σ (boundLeft d) (boundRight d) := by
  refine hasUnbiasedPair_of_forall_posDef _ _ (fun ρ σ hρ hρ1 hσ hσ1 => ?_) ρ σ hρ hσ
  exact hasUnbiasedPair_of_realOverlapStructure ρ σ ⟨hρ.posSemidef, hρ1⟩ ⟨hσ.posSemidef, hσ1⟩ _
    (hasRealOverlapStructure_of_posDef (fun A B hA hB => sign_lemma hd A B hA hB) ρ σ hρ hρ1 hσ hσ1)

/-- **Theorem (Pusey–Rudolph conjecture).** Any two density operators `ρ, σ` on `ℂ^d` admit
an unbiased pair of pure-state decompositions, with at most `1 + (d choose 2)` terms for `ρ`
and at most `max 1 (2d - 2)` terms for `σ`. -/
theorem hasUnbiasedPair (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    HasUnbiasedPair ρ σ (boundLeft d) (boundRight d) :=
  hasUnbiasedPair_of_orthogonalZeroProperty (orthogonalZeroProperty d) ρ σ hρ hσ

/-- **Main theorem, fully unfolded.** Let `ρ, σ` be density operators (positive semidefinite,
trace one) on `ℂ^d`. There are finite pure-state ensembles `ρ = ∑ i, p i • ψ i (ψ i)^*` and
`σ = ∑ j, q j • φ j (φ j)^*` (positive weights summing to one, unit vectors) with
`|ψ_i^* φ_j|^2 = tr(ρσ)` for all `i, j`; for `d ≥ 2` one may take at most `1 + (d choose 2)`
terms for `ρ` and at most `2d - 2` terms for `σ`. -/
theorem exists_unbiased_decompositions (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    ∃ (m n : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Fin d → ℂ) (q : Fin n → ℝ) (φ : Fin n → Fin d → ℂ),
      (2 ≤ d → m ≤ 1 + d.choose 2 ∧ n ≤ 2 * d - 2) ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
      ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) = ρ ∧
      (∀ j, 0 < q j) ∧ ∑ j, q j = 1 ∧ (∀ j, star (φ j) ⬝ᵥ φ j = 1) ∧
      ∑ j, (q j : ℂ) • vecMulVec (φ j) (star (φ j)) = σ ∧
      ∀ i j, Complex.normSq (star (ψ i) ⬝ᵥ φ j) = ((ρ * σ).trace).re := by
  obtain ⟨m, n, p, ψ, q, φ, hm, hn, h⟩ := hasUnbiasedPair ρ σ ⟨hρ, hρ1⟩ ⟨hσ, hσ1⟩
  refine ⟨m, n, p, ψ, q, φ, fun hd => ⟨hm, ?_⟩, h.left.pos, h.left.sum_eq_one, h.left.unit,
    h.left.decomp, h.right.pos, h.right.sum_eq_one, h.right.unit, h.right.decomp, h.unbiased⟩
  have : boundRight d = 2 * d - 2 := by unfold boundRight; omega
  omega

end PuseyRudolph
