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

/-! ### Auxiliary lemmas -/

/-- `tr(ψψ^* φφ^*) = |ψ^* φ|^2`. -/
lemma trace_pure_mul_pure (ψ φ : Fin d → ℂ) :
    (vecMulVec ψ (star ψ) * vecMulVec φ (star φ)).trace =
      (Complex.normSq (star ψ ⬝ᵥ φ) : ℂ) := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_star, dotProduct_comm φ, ← Complex.mul_conj]
  rfl

/-- Cauchy–Schwarz: `|ψ^* φ|^2 ≤ 1` for unit vectors. -/
lemma normSq_dotProduct_le_one {ψ φ : Fin d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : star φ ⬝ᵥ φ = 1) : Complex.normSq (star ψ ⬝ᵥ φ) ≤ 1 := by
  have h := (Matrix.PosDef.one (n := Fin d) (R := ℂ)).star_dotProduct_mulVec_mul_le ψ φ
  simp only [one_mulVec, hψ, hφ, mul_one] at h
  rw [mul_comm] at h
  change _ * (starRingEnd ℂ) _ ≤ 1 at h
  rw [Complex.mul_conj] at h
  exact_mod_cast h

/-- Jensen's inequality for the concave function `√`. -/
lemma sum_mul_sqrt_le {α : Type*} (s : Finset α) (w x : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hw1 : ∑ a ∈ s, w a = 1) (hx : ∀ a ∈ s, 0 ≤ x a) :
    ∑ a ∈ s, w a * Real.sqrt (x a) ≤ Real.sqrt (∑ a ∈ s, w a * x a) := by
  have := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum hw hw1 hx
  simpa [smul_eq_mul] using this

/-- The independent average of `|ψ_i^* φ_j|^2` is `tr(ρσ)`; only the decompositions are
needed. -/
theorem avg_normSq_eq_overlap_of_decomp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hρ : ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) = ρ)
    (hσ : ∑ j, (q j : ℂ) • vecMulVec (φ j) (star (φ j)) = σ) :
    ∑ i, ∑ j, p i * q j * Complex.normSq (star (ψ i) ⬝ᵥ φ j) = overlap ρ σ := by
  subst hρ hσ
  unfold overlap
  rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, trace_smul, trace_pure_mul_pure, smul_eq_mul]
  norm_cast

/-- The Jensen bound for decompositions with *nonnegative* weights (zero weights allowed). -/
theorem avgPureTraceDist_le_of_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hρ : ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) = ρ)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hφ : ∀ j, star (φ j) ⬝ᵥ φ j = 1)
    (hσ : ∑ j, (q j : ℂ) • vecMulVec (φ j) (star (φ j)) = σ) :
    avgPureTraceDist p ψ q φ ≤ Real.sqrt (1 - overlap ρ σ) := by
  have key := sum_mul_sqrt_le (Finset.univ : Finset (ι × κ)) (fun x => p x.1 * q x.2)
    (fun x => 1 - Complex.normSq (star (ψ x.1) ⬝ᵥ φ x.2))
    (fun x _ => mul_nonneg (hp x.1) (hq x.2))
    (by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp1, hq1, one_mul])
    (fun x _ => sub_nonneg.2 (normSq_dotProduct_le_one (hψ x.1) (hφ x.2)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  refine key.trans_eq ?_
  rw [← avg_normSq_eq_overlap_of_decomp hρ hσ]
  have h1 : ∑ i, ∑ j, p i * q j = 1 := by rw [← Finset.sum_mul_sum, hp1, hq1, one_mul]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1]

/-! ### The three statements -/

/-- The independent average of `|ψ_i^* φ_j|^2` is `tr(ρσ)`. -/
theorem avg_normSq_eq_overlap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hρ : IsEnsemble ρ p ψ) (hσ : IsEnsemble σ q φ) :
    ∑ i, ∑ j, p i * q j * Complex.normSq (star (ψ i) ⬝ᵥ φ j) = overlap ρ σ :=
  avg_normSq_eq_overlap_of_decomp hρ.decomp hσ.decomp

/-- **Jensen bound.** For any pure-state ensembles of `ρ` and `σ`, the average trace distance
is at most `√(1 - tr(ρσ))`. -/
theorem avgPureTraceDist_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (hρ : IsEnsemble ρ p ψ) (hσ : IsEnsemble σ q φ) :
    avgPureTraceDist p ψ q φ ≤ Real.sqrt (1 - overlap ρ σ) :=
  avgPureTraceDist_le_of_nonneg (fun i => (hρ.pos i).le) hρ.sum_eq_one hρ.unit hρ.decomp
    (fun j => (hσ.pos j).le) hσ.sum_eq_one hσ.unit hσ.decomp

/-- An unbiased pair attains the bound. -/
theorem avgPureTraceDist_eq_of_isUnbiasedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ} {φ : κ → Fin d → ℂ}
    (h : IsUnbiasedPair ρ σ p ψ q φ) :
    avgPureTraceDist p ψ q φ = Real.sqrt (1 - overlap ρ σ) := by
  unfold avgPureTraceDist pureTraceDist
  simp only [h.unbiased]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_mul_sum, h.left.sum_eq_one, h.right.sum_eq_one, one_mul, one_mul]

end PuseyRudolph
