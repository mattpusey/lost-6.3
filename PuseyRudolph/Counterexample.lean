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
  refine ⟨?_, ?_⟩
  · unfold rhoEx
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  · simp [rhoEx, trace_diagonal, Fin.sum_univ_four]
    norm_num

theorem sigmaEx_isDensity : IsDensity sigmaEx := by
  refine ⟨?_, ?_⟩
  · unfold sigmaEx
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  · simp [sigmaEx, trace_diagonal, Fin.sum_univ_four]
    norm_num

theorem rhoEx_sigmaEx_commute : Commute rhoEx sigmaEx := by
  unfold rhoEx sigmaEx Commute SemiconjBy
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  ring

theorem rank_rhoEx : rhoEx.rank = 3 := by
  classical
  unfold rhoEx
  rw [rank_diagonal, Fintype.card_subtype]
  rw [show (Finset.univ.filter fun i : Fin 4 => (![1/3, 1/3, 1/3, 0] : Fin 4 → ℂ) i ≠ 0) =
    {0, 1, 2} by ext i; fin_cases i <;> simp]
  rfl

theorem rank_sigmaEx : sigmaEx.rank = 3 := by
  classical
  unfold sigmaEx
  rw [rank_diagonal, Fintype.card_subtype]
  rw [show (Finset.univ.filter fun i : Fin 4 => (![1/3, 1/3, 0, 1/3] : Fin 4 → ℂ) i ≠ 0) =
    {0, 1, 3} by ext i; fin_cases i <;> simp]
  rfl

theorem overlap_rhoEx_sigmaEx : overlap rhoEx sigmaEx = 2 / 9 := by
  simp [overlap, rhoEx, sigmaEx, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_four]
  norm_num

/-- Any ensemble has at least `rank ρ` terms. -/
theorem IsEnsemble.rank_le_card {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (h : IsEnsemble ρ p ψ) : ρ.rank ≤ Fintype.card ι := by
  have hρ : ρ = (Matrix.of fun a i => ψ i a) *
      (Matrix.of fun i b => (p i : ℂ) * star (ψ i b)) := by
    rw [← h.decomp]
    ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hρ]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

/-! ### Auxiliary lemmas on ensembles -/

/-- Entries of a state in terms of an ensemble. -/
lemma IsEnsemble.apply {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (h : IsEnsemble ρ p ψ) (a b : Fin d) :
    ρ a b = ∑ i, (p i : ℂ) * (ψ i a * star (ψ i b)) := by
  rw [← h.decomp]
  simp [Matrix.sum_apply, vecMulVec_apply]

/-- Vectors of positive weight lie in the support: a vanishing diagonal entry of `ρ`
forces the corresponding coordinate of every `ψ i` to vanish. -/
lemma IsEnsemble.eq_zero_of_diag {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (h : IsEnsemble ρ p ψ) (c : Fin d) (hc : ρ c c = 0) (i : ι) : ψ i c = 0 := by
  have h1 := h.apply c c
  rw [hc] at h1
  have h2 : ∑ j, ((p j * Complex.normSq (ψ j c) : ℝ) : ℂ) = 0 := by
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
    push_cast
    ring
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (h.pos j).le (Complex.normSq_nonneg (ψ j c)))).1 h2 i (Finset.mem_univ _)
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (h.pos i).ne'
  · exact Complex.normSq_eq_zero.1 h4

/-- The quadratic form of a state in terms of an ensemble. -/
lemma IsEnsemble.quad {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (h : IsEnsemble ρ p ψ) (x : Fin d → ℂ) :
    star x ⬝ᵥ (ρ *ᵥ x) = ∑ i, ((p i * Complex.normSq (star x ⬝ᵥ ψ i) : ℝ) : ℂ) := by
  rw [← h.decomp]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
    vecMulVec_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [op_smul_eq_mul, star_dotProduct, Complex.star_def, Complex.normSq_conj, Complex.ofReal_mul,
    ← Complex.mul_conj, smul_eq_mul]
  ring

/-- Averaging the unbiasedness condition over the right ensemble: `ψ_i^* σ ψ_i = t`. -/
lemma IsUnbiasedPair.quad_left {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ}
    {φ : κ → Fin d → ℂ} (h : IsUnbiasedPair ρ σ p ψ q φ) (i : ι) :
    star (ψ i) ⬝ᵥ (σ *ᵥ ψ i) = (overlap ρ σ : ℂ) := by
  rw [h.right.quad]
  simp only [h.unbiased i]
  rw [← Complex.ofReal_sum, ← Finset.sum_mul, h.right.sum_eq_one, one_mul]

/-- Averaging the unbiasedness condition over the left ensemble: `φ_j^* ρ φ_j = t`. -/
lemma IsUnbiasedPair.quad_right {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ} {q : κ → ℝ}
    {φ : κ → Fin d → ℂ} (h : IsUnbiasedPair ρ σ p ψ q φ) (j : κ) :
    star (φ j) ⬝ᵥ (ρ *ᵥ φ j) = (overlap ρ σ : ℂ) := by
  rw [h.left.quad]
  have : ∀ i, Complex.normSq (star (φ j) ⬝ᵥ ψ i) = overlap ρ σ := fun i => by
    rw [star_dotProduct, Complex.star_def, Complex.normSq_conj, h.unbiased i j]
  simp only [this]
  rw [← Complex.ofReal_sum, ← Finset.sum_mul, h.left.sum_eq_one, one_mul]

lemma star_dotProduct_self_four (x : Fin 4 → ℂ) :
    star x ⬝ᵥ x = ((Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2) +
      Complex.normSq (x 3) : ℝ) : ℂ) := by
  simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, Complex.star_def]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]

lemma quad_rhoEx (x : Fin 4 → ℂ) :
    star x ⬝ᵥ (rhoEx *ᵥ x) = ((Complex.normSq (x 0) + Complex.normSq (x 1) +
      Complex.normSq (x 2)) / 3 : ℝ) := by
  simp only [rhoEx, mulVec_diagonal, dotProduct, Fin.sum_univ_four, Pi.star_apply,
    Complex.star_def]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simp
  ring

lemma quad_sigmaEx (x : Fin 4 → ℂ) :
    star x ⬝ᵥ (sigmaEx *ᵥ x) = ((Complex.normSq (x 0) + Complex.normSq (x 1) +
      Complex.normSq (x 3)) / 3 : ℝ) := by
  simp only [sigmaEx, mulVec_diagonal, dotProduct, Fin.sum_univ_four, Pi.star_apply,
    Complex.star_def]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simp
  ring

/-! ### Three-term ensembles are orthonormal -/

/-- If `N diag(p) N^* = I/3` for a square `3 × 3` matrix `N`, then `3 diag(p) N^* N = I`. -/
lemma three_terms (N : Matrix (Fin 3) (Fin 3) ℂ) (p : Fin 3 → ℝ)
    (h : ∀ a b, ∑ i, (p i : ℂ) * (N a i * star (N b i)) = if a = b then 1/3 else 0)
    (i k : Fin 3) :
    3 * (p i : ℂ) * ∑ a, star (N a i) * N a k = if i = k then 1 else 0 := by
  let W : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i b => 3 * (p i : ℂ) * star (N b i)
  have hNW : N * W = 1 := by
    ext a b
    have := h a b
    simp only [W, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    calc ∑ i, N a i * (3 * (p i : ℂ) * star (N b i))
        = 3 * ∑ i, (p i : ℂ) * (N a i * star (N b i)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; split_ifs <;> norm_num
  have hWN : W * N = 1 := mul_eq_one_comm.1 hNW
  have := congrFun (congrFun hWN i) k
  simp only [W, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- A three-term ensemble for a state that is `I/3` on a three-dimensional coordinate subspace
(and whose vectors live in that subspace) is orthogonal. -/
lemma ensemble_three_orth {ρ : Matrix (Fin 4) (Fin 4) ℂ} {p : Fin 3 → ℝ}
    {ψ : Fin 3 → Fin 4 → ℂ} (h : IsEnsemble ρ p ψ) (e : Fin 3 → Fin 4)
    (he : ∀ a b, ρ (e a) (e b) = if a = b then 1/3 else 0)
    (hdot : ∀ i k, star (ψ i) ⬝ᵥ ψ k = ∑ a, star (ψ i (e a)) * ψ k (e a))
    (i k : Fin 3) (hik : i ≠ k) : star (ψ i) ⬝ᵥ ψ k = 0 := by
  have h1 := three_terms (Matrix.of fun a i => ψ i (e a)) p
    (fun a b => by simp only [Matrix.of_apply]; rw [← h.apply, he]) i k
  simp only [Matrix.of_apply, ← hdot, hik, ↓reduceIte] at h1
  have h3 : (3 * (p i : ℂ)) ≠ 0 := by
    have := (h.pos i).ne'
    exact mul_ne_zero (by norm_num) (by exact_mod_cast this)
  exact (mul_eq_zero.1 h1).resolve_left h3

lemma rhoEx_side {p : Fin 3 → ℝ} {ψ : Fin 3 → Fin 4 → ℂ} (h : IsEnsemble rhoEx p ψ) :
    (∀ i, ψ i 3 = 0) ∧ ∀ i k, i ≠ k → star (ψ i) ⬝ᵥ ψ k = 0 := by
  have hz : ∀ i, ψ i 3 = 0 := h.eq_zero_of_diag 3 (by simp [rhoEx])
  refine ⟨hz, fun i k hik => ensemble_three_orth h ![0, 1, 2] ?_ ?_ i k hik⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [rhoEx]
  · intro i k
    simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hz]

lemma sigmaEx_side {q : Fin 3 → ℝ} {φ : Fin 3 → Fin 4 → ℂ} (h : IsEnsemble sigmaEx q φ) :
    (∀ j, φ j 2 = 0) ∧ ∀ j l, j ≠ l → star (φ j) ⬝ᵥ φ l = 0 := by
  have hz : ∀ j, φ j 2 = 0 := h.eq_zero_of_diag 2 (by simp [sigmaEx])
  refine ⟨hz, fun j l hjl => ensemble_three_orth h ![0, 1, 3] ?_ ?_ j l hjl⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [sigmaEx]
  · intro j l
    simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hz]

/-! ### Linear algebra in `ℂ²` and `ℝ³` -/

/-- No four vectors in `ℝ³` have this (nonsingular) Gram matrix. -/
lemma no_four_vectors (r0 r1 s0 s1 : Fin 3 → ℝ)
    (h00 : r0 ⬝ᵥ r0 = 4/9) (h01 : r0 ⬝ᵥ r1 = -2/9) (h11 : r1 ⬝ᵥ r1 = 4/9)
    (k00 : s0 ⬝ᵥ s0 = 4/9) (k01 : s0 ⬝ᵥ s1 = -2/9) (k11 : s1 ⬝ᵥ s1 = 4/9)
    (m00 : r0 ⬝ᵥ s0 = 0) (m01 : r0 ⬝ᵥ s1 = 0) (m10 : r1 ⬝ᵥ s0 = 0) (m11 : r1 ⬝ᵥ s1 = 0) :
    False := by
  let v : Fin 4 → Fin 3 → ℝ := ![r0, r1, s0, s1]
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun a k => v k a
  let H : Matrix (Fin 4) (Fin 4) ℝ :=
    !![3, 3/2, 0, 0; 3/2, 3, 0, 0; 0, 0, 3, 3/2; 0, 0, 3/2, 3]
  have hG : Aᵀ * A = Matrix.of fun k l => v k ⬝ᵥ v l := by
    ext k l
    simp [A, Matrix.mul_apply, dotProduct]
  have h10 : r1 ⬝ᵥ r0 = -2/9 := by rw [dotProduct_comm]; exact h01
  have k10 : s1 ⬝ᵥ s0 = -2/9 := by rw [dotProduct_comm]; exact k01
  have n00 : s0 ⬝ᵥ r0 = 0 := by rw [dotProduct_comm]; exact m00
  have n01 : s1 ⬝ᵥ r0 = 0 := by rw [dotProduct_comm]; exact m01
  have n10 : s0 ⬝ᵥ r1 = 0 := by rw [dotProduct_comm]; exact m10
  have n11 : s1 ⬝ᵥ r1 = 0 := by rw [dotProduct_comm]; exact m11
  have hGH : Aᵀ * A * H = 1 := by
    rw [hG]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [v, H, Matrix.mul_apply, Fin.sum_univ_four, h00, h01, h11, h10, k00, k01, k11, k10,
        m00, m01, m10, m11, n00, n01, n10, n11] <;> norm_num
  have h1 : (Aᵀ * A * H).rank ≤ 3 := by
    rw [Matrix.mul_assoc]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  rw [hGH, rank_one, Fintype.card_fin] at h1
  omega

/-- The (unnormalised) Bloch vector of `(x₀, x₁) ∈ ℂ²`, i.e. the coordinates of the traceless
part of `x x^*` in the Pauli basis. -/
noncomputable def bloch (x0 x1 : ℂ) : Fin 3 → ℝ :=
  ![2 * (starRingEnd ℂ x0 * x1).re, 2 * (starRingEnd ℂ x0 * x1).im,
    Complex.normSq x0 - Complex.normSq x1]

/-- `⟨T(x), T(y)⟩` in terms of the overlap `|x^* y|²`. -/
lemma bloch_dot (x0 x1 y0 y1 : ℂ) :
    bloch x0 x1 ⬝ᵥ bloch y0 y1 =
      2 * Complex.normSq (starRingEnd ℂ x0 * y0 + starRingEnd ℂ x1 * y1) -
        (Complex.normSq x0 + Complex.normSq x1) * (Complex.normSq y0 + Complex.normSq y1) := by
  simp only [bloch, dotProduct, Fin.sum_univ_three, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

lemma bloch_dot_self (x0 x1 : ℂ) :
    bloch x0 x1 ⬝ᵥ bloch x0 x1 = (Complex.normSq x0 + Complex.normSq x1) ^ 2 := by
  simp only [bloch, dotProduct, Fin.sum_univ_three, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The final contradiction in the shared plane `ℂ²`: with `a, b` the projections of `ψ₀, ψ₁`
and `c, d` the projections of `φ₀, φ₁`, the Gram relations are impossible. -/
lemma no_config (a0 a1 b0 b1 c0 c1 d0 d1 : ℂ)
    (ha : Complex.normSq a0 + Complex.normSq a1 = 2/3)
    (hb : Complex.normSq b0 + Complex.normSq b1 = 2/3)
    (hc : Complex.normSq c0 + Complex.normSq c1 = 2/3)
    (hd : Complex.normSq d0 + Complex.normSq d1 = 2/3)
    (hab : Complex.normSq (starRingEnd ℂ a0 * b0 + starRingEnd ℂ a1 * b1) = 1/9)
    (hcd : Complex.normSq (starRingEnd ℂ c0 * d0 + starRingEnd ℂ c1 * d1) = 1/9)
    (hac : Complex.normSq (starRingEnd ℂ a0 * c0 + starRingEnd ℂ a1 * c1) = 2/9)
    (had : Complex.normSq (starRingEnd ℂ a0 * d0 + starRingEnd ℂ a1 * d1) = 2/9)
    (hbc : Complex.normSq (starRingEnd ℂ b0 * c0 + starRingEnd ℂ b1 * c1) = 2/9)
    (hbd : Complex.normSq (starRingEnd ℂ b0 * d0 + starRingEnd ℂ b1 * d1) = 2/9) :
    False := by
  apply no_four_vectors (bloch a0 a1) (bloch b0 b1) (bloch c0 c1) (bloch d0 d1)
  · rw [bloch_dot_self, ha]; norm_num
  · rw [bloch_dot, ha, hb, hab]; norm_num
  · rw [bloch_dot_self, hb]; norm_num
  · rw [bloch_dot_self, hc]; norm_num
  · rw [bloch_dot, hc, hd, hcd]; norm_num
  · rw [bloch_dot_self, hd]; norm_num
  · rw [bloch_dot, ha, hc, hac]; norm_num
  · rw [bloch_dot, ha, hd, had]; norm_num
  · rw [bloch_dot, hb, hc, hbc]; norm_num
  · rw [bloch_dot, hb, hd, hbd]; norm_num

/-! ### Why three terms on each side are impossible -/

/-- **Why three terms on each side are impossible.** -/
theorem not_isUnbiasedPair_three_three
    (p : Fin 3 → ℝ) (ψ : Fin 3 → Fin 4 → ℂ) (q : Fin 3 → ℝ) (φ : Fin 3 → Fin 4 → ℂ) :
    ¬ IsUnbiasedPair rhoEx sigmaEx p ψ q φ := by
  intro h
  obtain ⟨hψ3, hψo⟩ := rhoEx_side h.left
  obtain ⟨hφ2, hφo⟩ := sigmaEx_side h.right
  have ht := overlap_rhoEx_sigmaEx
  have hψn : ∀ i, Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1) = 2/3 := by
    intro i
    have h1 := h.quad_left i
    rw [quad_sigmaEx, ht, hψ3 i, Complex.normSq_zero] at h1
    have h2 : (Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1) + 0) / 3 = 2 / 9 := by
      exact_mod_cast h1
    linarith
  have hφn : ∀ j, Complex.normSq (φ j 0) + Complex.normSq (φ j 1) = 2/3 := by
    intro j
    have h1 := h.quad_right j
    rw [quad_rhoEx, ht, hφ2 j, Complex.normSq_zero] at h1
    have h2 : (Complex.normSq (φ j 0) + Complex.normSq (φ j 1) + 0) / 3 = 2 / 9 := by
      exact_mod_cast h1
    linarith
  have hψ2 : ∀ i, Complex.normSq (ψ i 2) = 1/3 := by
    intro i
    have h1 := h.left.unit i
    rw [star_dotProduct_self_four, hψ3 i, Complex.normSq_zero] at h1
    have h2 : Complex.normSq (ψ i 0) + Complex.normSq (ψ i 1) + Complex.normSq (ψ i 2) + 0
        = 1 := by
      exact_mod_cast h1
    linarith [hψn i]
  have hφ3 : ∀ j, Complex.normSq (φ j 3) = 1/3 := by
    intro j
    have h1 := h.right.unit j
    rw [star_dotProduct_self_four, hφ2 j, Complex.normSq_zero] at h1
    have h2 : Complex.normSq (φ j 0) + Complex.normSq (φ j 1) + 0 + Complex.normSq (φ j 3)
        = 1 := by
      exact_mod_cast h1
    linarith [hφn j]
  have hcross : ∀ i j, Complex.normSq (starRingEnd ℂ (ψ i 0) * φ j 0 +
      starRingEnd ℂ (ψ i 1) * φ j 1) = 2/9 := by
    intro i j
    have h1 := h.unbiased i j
    rw [ht] at h1
    have e : star (ψ i) ⬝ᵥ φ j =
        starRingEnd ℂ (ψ i 0) * φ j 0 + starRingEnd ℂ (ψ i 1) * φ j 1 := by
      simp [dotProduct, Fin.sum_univ_four, hψ3, hφ2]
    rwa [e] at h1
  have hψψ : Complex.normSq (starRingEnd ℂ (ψ 0 0) * ψ 1 0 +
      starRingEnd ℂ (ψ 0 1) * ψ 1 1) = 1/9 := by
    have h0 := hψo 0 1 (by decide)
    have e : starRingEnd ℂ (ψ 0 0) * ψ 1 0 + starRingEnd ℂ (ψ 0 1) * ψ 1 1 =
        -(starRingEnd ℂ (ψ 0 2) * ψ 1 2) := by
      simp [dotProduct, Fin.sum_univ_four, hψ3] at h0
      linear_combination h0
    rw [e, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_conj, hψ2, hψ2]
    norm_num
  have hφφ : Complex.normSq (starRingEnd ℂ (φ 0 0) * φ 1 0 +
      starRingEnd ℂ (φ 0 1) * φ 1 1) = 1/9 := by
    have h0 := hφo 0 1 (by decide)
    have e : starRingEnd ℂ (φ 0 0) * φ 1 0 + starRingEnd ℂ (φ 0 1) * φ 1 1 =
        -(starRingEnd ℂ (φ 0 3) * φ 1 3) := by
      simp [dotProduct, Fin.sum_univ_four, hφ2] at h0
      linear_combination h0
    rw [e, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_conj, hφ3, hφ3]
    norm_num
  exact no_config (ψ 0 0) (ψ 0 1) (ψ 1 0) (ψ 1 1) (φ 0 0) (φ 0 1) (φ 1 0) (φ 1 1)
    (hψn 0) (hψn 1) (hφn 0) (hφn 1) hψψ hφφ (hcross 0 0) (hcross 0 1) (hcross 1 0) (hcross 1 1)

/-! ### Three terms and four terms suffice -/

/-- The Fourier vectors `ψ_j = (e₁ + ωʲ e₂ + ω²ʲ e₃)/√3` (`ω = exp(2πi/3)`), written with
`u = 1/√3`, so that `ω/√3 = -u/2 + i/2` and `ω²/√3 = -u/2 - i/2`. -/
noncomputable def psiEx (u : ℝ) : Fin 3 → Fin 4 → ℂ :=
  ![![(u : ℂ), (u : ℂ), (u : ℂ), 0],
    ![(u : ℂ), ⟨-u/2, 1/2⟩, ⟨-u/2, -1/2⟩, 0],
    ![(u : ℂ), ⟨-u/2, -1/2⟩, ⟨-u/2, 1/2⟩, 0]]

/-- The vectors `φ_{k,±} = √(2/3) e_k ± e₄/√3` (`k = 1, 2`), written with `u = 1/√3` and
`v = √(2/3)`. -/
noncomputable def phiEx (u v : ℝ) : Fin 4 → Fin 4 → ℂ :=
  ![![(v : ℂ), 0, 0, (u : ℂ)],
    ![(v : ℂ), 0, 0, -(u : ℂ)],
    ![0, (v : ℂ), 0, (u : ℂ)],
    ![0, (v : ℂ), 0, -(u : ℂ)]]

/-- The Fourier basis with weights `1/3` averages to `ρ`. -/
lemma psiEx_ensemble (u : ℝ) (hu : u * u = 1/3) :
    IsEnsemble rhoEx (fun _ => 1/3) (psiEx u) := by
  refine ⟨fun _ => by norm_num, by simp, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [psiEx, dotProduct, Fin.sum_univ_four, Complex.ext_iff] <;>
      (try refine ⟨?_, ?_⟩) <;> linarith [hu]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [psiEx, rhoEx, Fin.sum_univ_three, vecMulVec_apply, Complex.ext_iff] <;>
      (try refine ⟨?_, ?_⟩) <;> linarith [hu]

/-- The four vectors `φ_{k,±}` with weights `1/4` average to `σ`. -/
lemma phiEx_ensemble (u v : ℝ) (hu : u * u = 1/3) (hv : v * v = 2/3) :
    IsEnsemble sigmaEx (fun _ => 1/4) (phiEx u v) := by
  refine ⟨fun _ => by norm_num, by simp, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [phiEx, dotProduct, Fin.sum_univ_four, Complex.ext_iff] <;>
      linarith [hu, hv]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [phiEx, sigmaEx, Fin.sum_univ_four, vecMulVec_apply, Complex.ext_iff] <;>
      linarith [hu, hv]

/-- Every squared overlap is `(1/3)(2/3) = 2/9`. -/
lemma psiEx_phiEx_unbiased (u v : ℝ) (hu : u * u = 1/3) (hv : v * v = 2/3) (i : Fin 3)
    (j : Fin 4) : Complex.normSq (star (psiEx u i) ⬝ᵥ phiEx u v j) = 2/9 := by
  have huv : (u * u) * (v * v) = 2/9 := by rw [hu, hv]; norm_num
  fin_cases i <;> fin_cases j <;>
    simp [psiEx, phiEx, dotProduct, Fin.sum_univ_four, Complex.normSq_apply] <;>
    nlinarith [hu, hv, huv]

/-- **Three terms and four terms suffice.** -/
theorem exists_isUnbiasedPair_three_four :
    ∃ (p : Fin 3 → ℝ) (ψ : Fin 3 → Fin 4 → ℂ) (q : Fin 4 → ℝ) (φ : Fin 4 → Fin 4 → ℂ),
      IsUnbiasedPair rhoEx sigmaEx p ψ q φ := by
  have hu : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1/3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hv : Real.sqrt (2/3) * Real.sqrt (2/3) = 2/3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun _ => 1/3, psiEx (Real.sqrt 3)⁻¹, fun _ => 1/4,
    phiEx (Real.sqrt 3)⁻¹ (Real.sqrt (2/3)), psiEx_ensemble _ hu, phiEx_ensemble _ _ hu hv,
    fun i j => ?_⟩
  rw [overlap_rhoEx_sigmaEx]
  exact psiEx_phiEx_unbiased _ _ hu hv i j

/-! ### At least seven terms -/

/-- Reindexing an ensemble along an equivalence. -/
lemma IsEnsemble.comp_equiv {d : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (h : IsEnsemble ρ p ψ) (e : ι' ≃ ι) : IsEnsemble ρ (p ∘ e) (ψ ∘ e) where
  pos i := h.pos (e i)
  sum_eq_one := by rw [← h.sum_eq_one]; exact e.sum_comp p
  unit i := h.unit (e i)
  decomp := by
    rw [← h.decomp]
    exact e.sum_comp (fun i => (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)))

/-- **Proposition (page 5).** Every unbiased pair of decompositions of the two commuting
rank-three states `rhoEx`, `sigmaEx` has at least seven terms in total (and seven suffice by
`exists_isUnbiasedPair_three_four`), although `rank ρ + rank σ = 6`. -/
theorem seven_le_of_isUnbiasedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (ψ : ι → Fin 4 → ℂ) (q : κ → ℝ) (φ : κ → Fin 4 → ℂ)
    (h : IsUnbiasedPair rhoEx sigmaEx p ψ q φ) :
    7 ≤ Fintype.card ι + Fintype.card κ := by
  have h1 := h.left.rank_le_card
  have h2 := h.right.rank_le_card
  rw [rank_rhoEx] at h1
  rw [rank_sigmaEx] at h2
  by_contra hlt
  have hι : Fintype.card ι = 3 := by omega
  have hκ : Fintype.card κ = 3 := by omega
  let e : ι ≃ Fin 3 := Fintype.equivFinOfCardEq hι
  let f : κ ≃ Fin 3 := Fintype.equivFinOfCardEq hκ
  exact not_isUnbiasedPair_three_three (p ∘ e.symm) (ψ ∘ e.symm) (q ∘ f.symm) (φ ∘ f.symm)
    ⟨h.left.comp_equiv e.symm, h.right.comp_equiv f.symm, fun i j => h.unbiased _ _⟩

end PuseyRudolph
