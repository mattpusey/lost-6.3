/-
Assembly of the main theorem of `pusey-rudolph-proof.tex`.
-/
import PuseyRudolph.SignLemma
import PuseyRudolph.RealOverlap
import PuseyRudolph.SecondEnsemble
import PuseyRudolph.Singular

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

end PuseyRudolph
