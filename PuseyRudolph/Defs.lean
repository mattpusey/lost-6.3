/-
Shared definitions for the formalisation of `pusey-rudolph-proof.tex`
("Unbiased decompositions in every dimension").
-/
import Mathlib

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-- A density operator on `ℂ^d`: positive semidefinite with unit trace. -/
structure IsDensity (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop where
  posSemidef : ρ.PosSemidef
  trace_eq_one : ρ.trace = 1

/-- `(p, ψ)` is a finite pure-state ensemble for `ρ`: positive weights summing to one,
unit vectors, and `ρ = ∑ i, p i • ψ i (ψ i)*`. -/
structure IsEnsemble {ι : Type*} [Fintype ι] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℝ) (ψ : ι → Fin d → ℂ) : Prop where
  pos : ∀ i, 0 < p i
  sum_eq_one : ∑ i, p i = 1
  unit : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1
  decomp : ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) = ρ

/-- The Hilbert–Schmidt overlap `t = tr(ρσ)` (a real number for Hermitian `ρ, σ`). -/
noncomputable def overlap (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ := ((ρ * σ).trace).re

/-- An *unbiased* pair of decompositions: equation (1) of the paper,
`|ψ_i^* φ_j|^2 = tr(ρσ)` for every `i, j`. -/
structure IsUnbiasedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℝ) (ψ : ι → Fin d → ℂ) (q : κ → ℝ) (φ : κ → Fin d → ℂ) : Prop where
  left : IsEnsemble ρ p ψ
  right : IsEnsemble σ q φ
  unbiased : ∀ i j, Complex.normSq (star (ψ i) ⬝ᵥ φ j) = overlap ρ σ

/-- The signed permutation matrix sending `e_j` to `s j • e_{π j}`. -/
def signedPerm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if π j = i then (((s j : ℤˣ) : ℤ) : ℝ) else 0

/-- The orthogonal-group zero theorem in dimension `d` (the Lemma on the page
"The orthogonal-group zero theorem"; Musin's Theorem 1.1 with `k = d`):
every continuous map from `O(d)` to symmetric zero-diagonal matrices that is equivariant
under signed permutation matrices, `F (U P) = Pᵀ F(U) P`, has a zero. -/
def OrthogonalZeroProperty (d : ℕ) : Prop :=
  ∀ F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ,
    ContinuousOn F (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) →
    (∀ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, (F U).IsSymm ∧ ∀ i, F U i i = 0) →
    (∀ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ),
      F (U * signedPerm π s) = (signedPerm π s)ᵀ * F U * signedPerm π s) →
    ∃ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, F U = 0

/-- Bound on the number of terms in the first ensemble. -/
def boundLeft (d : ℕ) : ℕ := 1 + d.choose 2

/-- Bound on the number of terms in the second ensemble (`2d - 2` for `d ≥ 2`). -/
def boundRight (d : ℕ) : ℕ := max 1 (2 * d - 2)

/-- The statement of the main theorem for a given pair of states, with explicit size bounds. -/
def HasUnbiasedPair (ρ σ : Matrix (Fin d) (Fin d) ℂ) (M N : ℕ) : Prop :=
  ∃ (m n : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Fin d → ℂ) (q : Fin n → ℝ) (φ : Fin n → Fin d → ℂ),
    m ≤ M ∧ n ≤ N ∧ IsUnbiasedPair ρ σ p ψ q φ

/-- Output of page 1 of the paper (equation (3)): an ensemble for `ρ` together with
unnormalised columns `w j` summing to `σ` such that every overlap `ψ_i^* w_j` is real with
a square independent of `i`. -/
def HasRealOverlapStructure (ρ σ : Matrix (Fin d) (Fin d) ℂ) (M : ℕ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Fin d → ℂ) (w : Fin d → Fin d → ℂ) (a : Fin d → ℝ),
    m ≤ M ∧ IsEnsemble ρ p ψ ∧
    ∑ j, vecMulVec (w j) (star (w j)) = σ ∧
    LinearIndependent ℂ w ∧
    ∀ i j, (star (ψ i) ⬝ᵥ w j).im = 0 ∧ (star (ψ i) ⬝ᵥ w j).re ^ 2 = a j

end PuseyRudolph
