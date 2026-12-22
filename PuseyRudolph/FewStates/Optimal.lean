/-
Companion note `pusey-rudolph-few-states.tex`, Section 4: `3 + 3` members do not suffice for the
full-rank state `ρ = σ = diag(4,4,1)/9`, so `3 + 4` is optimal for states on `ℂ^3`.
-/
import PuseyRudolph.FewStates.Small

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace PuseyRudolph.FewStates

/-- The full-rank state `diag(4,4,1)/9` on `ℂ^3`. -/
noncomputable def rhoThree : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![4/9, 4/9, 1/9]

theorem rhoThree_posDef : rhoThree.PosDef := by
  unfold rhoThree
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simp

theorem rhoThree_isDensity : IsDensity rhoThree := by
  refine ⟨rhoThree_posDef.posSemidef, ?_⟩
  simp [rhoThree, trace_diagonal, Fin.sum_univ_three]
  norm_num

theorem rank_rhoThree : rhoThree.rank = 3 := by
  simpa using rank_of_isUnit _ rhoThree_posDef.isUnit

lemma overlap_rhoThree : overlap rhoThree rhoThree = 11 / 27 := by
  simp [overlap, rhoThree, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_three]
  norm_num

/-- Members of a three-term ensemble for `rhoThree` with the right average overlap: their
components have fixed size, and distinct members are orthogonal with respect to `ρ⁻¹`. -/
lemma rhoThree_side {p : Fin 3 → ℝ} {ψ : Fin 3 → Fin 3 → ℂ} (h : IsEnsemble rhoThree p ψ)
    (ht : ∀ i, star (ψ i) ⬝ᵥ (rhoThree *ᵥ ψ i) = ((11 / 27 : ℝ) : ℂ)) :
    (∀ i, Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1) = 8 / 9) ∧
    (∀ i, Complex.normSq (ψ i 2) = 1 / 9) ∧
    ∀ i k, i ≠ k → conj (ψ i 0) * ψ k 0 + conj (ψ i 1) * ψ k 1 =
      -(4 * (conj (ψ i 2) * ψ k 2)) := by
  have h1 : ∀ i, Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1) + Complex.normSq (ψ i 2) = 1 := by
    intro i
    have := h.unit i
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self] at this
    exact_mod_cast this
  have h2 : ∀ i, 4 / 9 * (Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1)) +
      1 / 9 * Complex.normSq (ψ i 2) = 11 / 27 := by
    intro i
    have h3 : star (ψ i) ⬝ᵥ (rhoThree *ᵥ ψ i) =
        ((4 / 9 * (Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1)) +
          1 / 9 * Complex.normSq (ψ i 2) : ℝ) : ℂ) := by
      simp only [rhoThree, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Pi.star_apply,
        Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      simp only [Complex.normSq_eq_conj_mul_self]
      ring
    have := h3.symm.trans (ht i)
    exact_mod_cast this
  refine ⟨fun i => by linarith [h1 i, h2 i], fun i => by linarith [h1 i, h2 i], ?_⟩
  intro i k hik
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) * (Real.sqrt 3 : ℝ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  let c : Fin 3 → ℂ := ![(Real.sqrt 3 : ℝ) / 2, (Real.sqrt 3 : ℝ) / 2, (Real.sqrt 3 : ℝ)]
  have hc : ∀ a, star (c a) = c a := by
    intro a
    fin_cases a <;> simp [c, Complex.conj_ofReal]
  have h4 := three_terms (Matrix.of fun a i => c a * ψ i a) p (fun a b => by
    have h5 : ∑ i, (p i : ℂ) * (c a * ψ i a * star (c b * ψ i b)) =
        c a * c b * rhoThree a b := by
      rw [h.apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', hc]; ring
    simp only [Matrix.of_apply]
    rw [h5]
    fin_cases a <;> fin_cases b <;> simp [rhoThree, c] <;> linear_combination (1 / 9) * hs) i k
  rw [ite_eq_right hik] at h4
  have h5 : (3 * (p i : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast (h.pos i).ne')
  have h6 := (mul_eq_zero.mp h4).resolve_left h5
  simp only [Matrix.of_apply, Fin.sum_univ_three, star_mul', hc] at h6
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def] at h6
  linear_combination (4 / 3) * h6 - (1 / 3) * (conj (ψ i 0) * ψ k 0 + conj (ψ i 1) * ψ k 1 +
    4 * (conj (ψ i 2) * ψ k 2)) * hs

/-- Removing a term of modulus `1/9` from an overlap of modulus `√(11/27)`. -/
lemma cross_bound (z w : ℂ) (h1 : Complex.normSq (z + w) = 11 / 27)
    (h2 : Complex.normSq w = 1 / 81) : (2 * Complex.normSq z - 64 / 81) ^ 2 ≤ 1 / 9 := by
  set R := (z.re + w.re) * w.re + (z.im + w.im) * w.im with hR
  have h3 : Complex.normSq z = 34 / 81 - 2 * R := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, hR] at *
    linear_combination h1 + h2
  have h4 : R ^ 2 ≤ (23 / 324) ^ 2 := by
    have h5 : R ^ 2 ≤ Complex.normSq (z + w) * Complex.normSq w := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, hR]
      nlinarith [sq_nonneg ((z.re + w.re) * w.im - (z.im + w.im) * w.re)]
    rw [h1, h2] at h5
    linarith
  have h5 := abs_le_of_sq_le_sq' h4 (by norm_num)
  rw [h3]
  nlinarith [h5.1, h5.2]

/-- Four vectors in `ℝ^3` have a singular Gram matrix. -/
lemma gram_four (r0 r1 s0 s1 : Fin 3 → ℝ) (a b : ℝ)
    (h00 : r0 ⬝ᵥ r0 = a) (h01 : r0 ⬝ᵥ r1 = b) (h11 : r1 ⬝ᵥ r1 = a)
    (k00 : s0 ⬝ᵥ s0 = a) (k01 : s0 ⬝ᵥ s1 = b) (k11 : s1 ⬝ᵥ s1 = a) :
    det !![a, b, r0 ⬝ᵥ s0, r0 ⬝ᵥ s1; b, a, r1 ⬝ᵥ s0, r1 ⬝ᵥ s1;
      r0 ⬝ᵥ s0, r1 ⬝ᵥ s0, a, b; r0 ⬝ᵥ s1, r1 ⬝ᵥ s1, b, a] = 0 := by
  let v : Fin 4 → Fin 3 → ℝ := ![r0, r1, s0, s1]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k => (Fin.cons (0 : ℝ) (v k) : Fin 4 → ℝ) i
  have hA : A.det = 0 := det_eq_zero_of_row_eq_zero 0 (fun k => by simp [A])
  have h10 : r1 ⬝ᵥ r0 = b := by rw [dotProduct_comm]; exact h01
  have k10 : s1 ⬝ᵥ s0 = b := by rw [dotProduct_comm]; exact k01
  have hG : !![a, b, r0 ⬝ᵥ s0, r0 ⬝ᵥ s1; b, a, r1 ⬝ᵥ s0, r1 ⬝ᵥ s1;
      r0 ⬝ᵥ s0, r1 ⬝ᵥ s0, a, b; r0 ⬝ᵥ s1, r1 ⬝ᵥ s1, b, a] = Aᵀ * A := by
    have h : Aᵀ * A = Matrix.of fun k l => v k ⬝ᵥ v l := by
      ext k l
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
      rw [Fin.sum_univ_succ]
      simp
    rw [h]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [v, h00, h01, h10, h11, k00, k01, k10, k11, dotProduct_comm s0, dotProduct_comm s1]
  rw [hG, det_mul, det_transpose, hA, zero_mul]

/-- Two planar trines in `ℝ^3` cannot be almost orthogonal to each other. -/
lemma no_trines (r s : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i k, r i ⬝ᵥ r k = if i = k then 64 / 81 else -32 / 81)
    (hs : ∀ i k, s i ⬝ᵥ s k = if i = k then 64 / 81 else -32 / 81)
    (hm : ∀ i j, (r i ⬝ᵥ s j) ^ 2 ≤ 1 / 9) : False := by
  have hsum : ∀ r : Fin 3 → Fin 3 → ℝ,
      (∀ i k, r i ⬝ᵥ r k = if i = k then 64 / 81 else -32 / 81) → r 2 = -(r 0 + r 1) := by
    intro r hr
    have h0 : (r 2 + (r 0 + r 1)) ⬝ᵥ (r 2 + (r 0 + r 1)) = 0 := by
      simp only [add_dotProduct, dotProduct_add, hr]
      simp; norm_num
    exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.mp h0)
  have h2r := hsum r hr
  have h2s := hsum s hs
  have hdet := gram_four (r 0) (r 1) (s 0) (s 1) (64 / 81) (-32 / 81) (by simpa using hr 0 0)
    (by simpa using hr 0 1) (by simpa using hr 1 1) (by simpa using hs 0 0)
    (by simpa using hs 0 1) (by simpa using hs 1 1)
  have m00 := hm 0 0
  have m01 := hm 0 1
  have m02 := hm 0 2
  have m10 := hm 1 0
  have m11 := hm 1 1
  have m12 := hm 1 2
  have m20 := hm 2 0
  have m21 := hm 2 1
  have m22 := hm 2 2
  rw [h2r] at m20 m21 m22
  rw [h2s] at m02 m12 m22
  simp only [neg_dotProduct, dotProduct_neg, add_dotProduct, dotProduct_add] at m02 m12 m20 m21 m22
  generalize r 0 ⬝ᵥ s 0 = a at *
  generalize r 0 ⬝ᵥ s 1 = b at *
  generalize r 1 ⬝ᵥ s 0 = c at *
  generalize r 1 ⬝ᵥ s 1 = e at *
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at hdet
  nlinarith [sq_nonneg (a * e - b * c)]

/-- There is no unbiased pair with three and three members for `ρ = σ = diag(4,4,1)/9`. -/
theorem not_isUnbiasedPair_rhoThree (p : Fin 3 → ℝ) (ψ : Fin 3 → Fin 3 → ℂ) (q : Fin 3 → ℝ)
    (φ : Fin 3 → Fin 3 → ℂ) : ¬ IsUnbiasedPair rhoThree rhoThree p ψ q φ := by
  intro h
  obtain ⟨hn, hy, ho⟩ := rhoThree_side h.left (fun i => by
    rw [h.quad_left i, overlap_rhoThree])
  obtain ⟨hn', hy', ho'⟩ := rhoThree_side h.right (fun i => by
    rw [h.quad_right i, overlap_rhoThree])
  have trine : ∀ ψ : Fin 3 → Fin 3 → ℂ,
      (∀ i, Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1) = 8 / 9) →
      (∀ i, Complex.normSq (ψ i 2) = 1 / 9) →
      (∀ i k, i ≠ k → conj (ψ i 0) * ψ k 0 + conj (ψ i 1) * ψ k 1 =
        -(4 * (conj (ψ i 2) * ψ k 2))) →
      ∀ i k, bloch (ψ i 0) (ψ i 1) ⬝ᵥ bloch (ψ k 0) (ψ k 1) =
        if i = k then 64 / 81 else -32 / 81 := by
    intro ψ hn hy ho i k
    split_ifs with hik
    · subst hik; rw [bloch_dot_self, hn]; norm_num
    · rw [bloch_dot, ho i k hik, hn, hn]
      simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_conj, hy]
      norm_num [Complex.normSq_apply]
  refine no_trines (fun i => bloch (ψ i 0) (ψ i 1)) (fun j => bloch (φ j 0) (φ j 1))
    (trine ψ hn hy ho) (trine φ hn' hy' ho') (fun i j => ?_)
  rw [bloch_dot, hn, hn']
  have h1 := h.unbiased i j
  rw [overlap_rhoThree] at h1
  have h2 : star (ψ i) ⬝ᵥ φ j =
      (conj (ψ i 0) * φ j 0 + conj (ψ i 1) * φ j 1) + conj (ψ i 2) * φ j 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [h2] at h1
  have h3 := cross_bound _ _ h1 (by
    rw [Complex.normSq_mul, Complex.normSq_conj, hy, hy']; norm_num)
  convert h3 using 2
  norm_num

/-- **Optimality of `3 + 4`.** Every unbiased pair for the full-rank state `diag(4,4,1)/9` and
itself has at least seven members. -/
theorem seven_le {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (ψ : ι → Fin 3 → ℂ)
    (q : κ → ℝ) (φ : κ → Fin 3 → ℂ) (h : IsUnbiasedPair rhoThree rhoThree p ψ q φ) :
    7 ≤ Fintype.card ι + Fintype.card κ := by
  have h1 := h.left.rank_le_card
  have h2 := h.right.rank_le_card
  rw [rank_rhoThree] at h1 h2
  by_contra hlt
  let e : ι ≃ Fin 3 := Fintype.equivFinOfCardEq (by omega)
  let f : κ ≃ Fin 3 := Fintype.equivFinOfCardEq (by omega)
  exact not_isUnbiasedPair_rhoThree (p ∘ e.symm) (ψ ∘ e.symm) (q ∘ f.symm) (φ ∘ f.symm)
    ⟨h.left.comp_equiv e.symm, h.right.comp_equiv f.symm, fun i j => h.unbiased _ _⟩

/-- In particular `3 + 3` members do not suffice for all pairs of full-rank states on `ℂ^3`. -/
theorem not_forall_three_three : ¬ ∀ ρ σ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosDef → σ.PosDef →
    ρ.trace = 1 → σ.trace = 1 → HasUnbiasedPair ρ σ 3 3 := by
  intro hall
  obtain ⟨m, n, p, ψ, q, φ, hm, hn, h⟩ := hall rhoThree rhoThree rhoThree_posDef rhoThree_posDef
    rhoThree_isDensity.trace_eq_one rhoThree_isDensity.trace_eq_one
  have := seven_le p ψ q φ h
  simp only [Fintype.card_fin] at this
  omega

end PuseyRudolph.FewStates
