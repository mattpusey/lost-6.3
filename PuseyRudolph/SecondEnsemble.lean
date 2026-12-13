/-
Page 3 of the paper: "Completing the second ensemble" (balanced pairs and rotations).
-/
import PuseyRudolph.Defs

open Matrix
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

/-! Auxiliary lemmas for page 3 of the paper. Throughout, `(p, ψ)` is the first ensemble,
`w j` are the columns from (3) and `t = tr(ρσ)`. -/
namespace SecondEnsembleAux

variable {ι : Type*} [Fintype ι]

lemma dot_vecMulVec_mulVec (a x : Fin d → ℂ) :
    star x ⬝ᵥ (vecMulVec a (star a) *ᵥ x) = (star x ⬝ᵥ a) * (star a ⬝ᵥ x) := by
  rw [vecMulVec_mulVec]
  simp [dotProduct_smul, mul_comm]

lemma star_dot_swap (a x : Fin d → ℂ) : star x ⬝ᵥ a = star (star a ⬝ᵥ x) := by
  rw [star_dotProduct]

lemma avg {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (hE : IsEnsemble ρ p ψ) (x : Fin d → ℂ) :
    ∑ i, p i * Complex.normSq (star (ψ i) ⬝ᵥ x) = (star x ⬝ᵥ (ρ *ᵥ x)).re := by
  rw [← hE.decomp, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, dot_vecMulVec_mulVec, star_dot_swap (ψ i) x]
  simp [Complex.normSq_apply]

lemma trace_mul_vecMulVec (A : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    trace (A * vecMulVec x (star x)) = star x ⬝ᵥ (A *ᵥ x) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma trace_vecMulVec_star (x : Fin d → ℂ) :
    trace (vecMulVec x (star x)) = star x ⬝ᵥ x := by
  rw [trace_vecMulVec, dotProduct_comm]

/-- The columns that are already balanced. -/
def Good (ψ : ι → Fin d → ℂ) (t : ℝ) (b : Fin d → ℂ) : Prop :=
  ∀ i, Complex.normSq (star (ψ i) ⬝ᵥ b) = t * (star b ⬝ᵥ b).re

lemma good_of_const {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (hE : IsEnsemble ρ p ψ) {t K : ℝ} {b : Fin d → ℂ}
    (hK : ∀ i, Complex.normSq (star (ψ i) ⬝ᵥ b) = K)
    (hb : (star b ⬝ᵥ (ρ *ᵥ b)).re = t * (star b ⬝ᵥ b).re) : Good ψ t b := by
  intro i
  rw [hK i, ← hb, ← avg hE]
  simp [hK, ← Finset.sum_mul, hE.sum_eq_one]

/-- The linear functional `X ↦ tr((ρ - t) X)`. -/
noncomputable def G (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (trace (ρ * X)).re - t * (trace X).re

/-- The quadratic form `g(x) = x^*(ρ - t)x`. -/
noncomputable def g (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (x : Fin d → ℂ) : ℝ :=
  (star x ⬝ᵥ (ρ *ᵥ x)).re - t * (star x ⬝ᵥ x).re

lemma g_eq_G (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (x : Fin d → ℂ) :
    g ρ t x = G ρ t (vecMulVec x (star x)) := by
  unfold g G
  rw [trace_mul_vecMulVec, trace_vecMulVec_star]

lemma G_add (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    G ρ t (X + Y) = G ρ t X + G ρ t Y := by
  simp only [G, Matrix.mul_add, trace_add, Complex.add_re]
  ring

lemma G_smul (ρ : Matrix (Fin d) (Fin d) ℂ) (t r : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    G ρ t ((r : ℂ) • X) = r * G ρ t X := by
  simp only [G, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

lemma G_sum {κ : Type*} (s : Finset κ) (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ)
    (X : κ → Matrix (Fin d) (Fin d) ℂ) :
    G ρ t (∑ k ∈ s, X k) = ∑ k ∈ s, G ρ t (X k) := by
  simp only [G, trace_sum, Complex.re_sum, Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma vecMulVec_smul_self (z : ℂ) (x : Fin d → ℂ) :
    vecMulVec (z • x) (star (z • x)) = ((Complex.normSq z : ℝ) : ℂ) • vecMulVec x (star x) := by
  ext a b
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_smul, Pi.star_apply,
    Matrix.smul_apply, Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

lemma g_smul (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (z : ℂ) (x : Fin d → ℂ) :
    g ρ t (z • x) = Complex.normSq z * g ρ t x := by
  rw [g_eq_G, g_eq_G, vecMulVec_smul_self, G_smul]

lemma g_continuous (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : Continuous (g ρ t) := by
  unfold g
  fun_prop

/-- `rot c s v w = c v + i s w`. -/
noncomputable def rot (c s : ℝ) (v w : Fin d → ℂ) : Fin d → ℂ :=
  (c : ℂ) • v + ((s : ℂ) * Complex.I) • w

lemma rot_dot (φ : Fin d → ℂ) (c s : ℝ) (v w : Fin d → ℂ) :
    star φ ⬝ᵥ rot c s v w = c * (star φ ⬝ᵥ v) + (s * Complex.I) * (star φ ⬝ᵥ w) := by
  simp [rot, dotProduct_add, dotProduct_smul]

lemma rot_normSq {φ v w : Fin d → ℂ} (c s : ℝ) (hv : (star φ ⬝ᵥ v).im = 0)
    (hw : (star φ ⬝ᵥ w).im = 0) :
    Complex.normSq (star φ ⬝ᵥ rot c s v w) =
      c ^ 2 * (star φ ⬝ᵥ v).re ^ 2 + s ^ 2 * (star φ ⬝ᵥ w).re ^ 2 := by
  rw [rot_dot, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, hv, hw]
  ring

lemma rot_vecMulVec {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v w : Fin d → ℂ) :
    vecMulVec (rot c s v w) (star (rot c s v w)) +
        vecMulVec (rot (-s) c v w) (star (rot (-s) c v w)) =
      vecMulVec v (star v) + vecMulVec w (star w) := by
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext a b
  simp only [rot, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_smul,
    Pi.star_apply, Matrix.add_apply, RCLike.star_def, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_neg, Complex.ofReal_neg]
  linear_combination (v a * (starRingEnd ℂ) (v b) + w a * (starRingEnd ℂ) (w b)) * hcs' -
    ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) * w a * (starRingEnd ℂ) (w b) * Complex.I_sq

lemma exists_rot_zero (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (v w : Fin d → ℂ)
    (hv : 0 ≤ g ρ t v) (hw : g ρ t w ≤ 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ g ρ t (rot c s v w) = 0 := by
  have hg := g_continuous ρ t
  let f : ℝ → ℝ := fun θ => g ρ t (rot (Real.cos θ) (Real.sin θ) v w)
  have hcont : Continuous f := by
    simp only [f, rot]
    fun_prop
  have h0 : f 0 = g ρ t v := by simp [f, rot]
  have h1 : f (Real.pi / 2) = g ρ t w := by simp [f, rot, g_smul]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ Real.pi / 2)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) from
      ⟨by rw [h1]; exact hw, by rw [h0]; exact hv⟩)
  exact ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ, hθ⟩

lemma dot_sqrt_smul (φ x : Fin d → ℂ) {α : ℝ} (hα : 0 ≤ α) {a : ℝ}
    (h : (star φ ⬝ᵥ x).im = 0 ∧ (star φ ⬝ᵥ x).re ^ 2 = a) :
    (star φ ⬝ᵥ (((Real.sqrt α : ℝ) : ℂ) • x)).im = 0 ∧
      (star φ ⬝ᵥ (((Real.sqrt α : ℝ) : ℂ) • x)).re ^ 2 = α * a := by
  rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h.1, mul_pow,
    Real.sq_sqrt hα, h.2]
  simp

lemma pair {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (hE : IsEnsemble ρ p ψ) (t : ℝ) {w : Fin d → Fin d → ℂ} {a : Fin d → ℝ}
    (hro : ∀ i j, (star (ψ i) ⬝ᵥ w j).im = 0 ∧ (star (ψ i) ⬝ᵥ w j).re ^ 2 = a j)
    (j k : Fin d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α * g ρ t (w j) + β * g ρ t (w k) = 0) (hpos : 0 ≤ α * g ρ t (w j)) :
    ∃ b₁ b₂ : Fin d → ℂ, Good ψ t b₁ ∧ Good ψ t b₂ ∧
      vecMulVec b₁ (star b₁) + vecMulVec b₂ (star b₂) =
        (α : ℂ) • vecMulVec (w j) (star (w j)) + (β : ℂ) • vecMulVec (w k) (star (w k)) := by
  set v := ((Real.sqrt α : ℝ) : ℂ) • w j with hv
  set u := ((Real.sqrt β : ℝ) : ℂ) • w k with hu
  have hnα : Complex.normSq ((Real.sqrt α : ℝ) : ℂ) = α := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hα]
  have hnβ : Complex.normSq ((Real.sqrt β : ℝ) : ℂ) = β := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hβ]
  have hgv : g ρ t v = α * g ρ t (w j) := by rw [hv, g_smul, hnα]
  have hgu : g ρ t u = β * g ρ t (w k) := by rw [hu, g_smul, hnβ]
  obtain ⟨c, s, hcs, h1⟩ :=
    exists_rot_zero ρ t v u (by rw [hgv]; exact hpos) (by rw [hgu]; linarith)
  have hsumvv := rot_vecMulVec hcs v u
  have h2 : g ρ t (rot (-s) c v u) = 0 := by
    have := congrArg (G ρ t) hsumvv
    rw [G_add, G_add, ← g_eq_G, ← g_eq_G, ← g_eq_G, ← g_eq_G] at this
    linarith
  have hov : ∀ i, (star (ψ i) ⬝ᵥ v).im = 0 ∧ (star (ψ i) ⬝ᵥ v).re ^ 2 = α * a j :=
    fun i => dot_sqrt_smul _ _ hα (hro i j)
  have hou : ∀ i, (star (ψ i) ⬝ᵥ u).im = 0 ∧ (star (ψ i) ⬝ᵥ u).re ^ 2 = β * a k :=
    fun i => dot_sqrt_smul _ _ hβ (hro i k)
  have good : ∀ c' s' : ℝ, g ρ t (rot c' s' v u) = 0 → Good ψ t (rot c' s' v u) := by
    intro c' s' hg
    refine good_of_const hE (K := c' ^ 2 * (α * a j) + s' ^ 2 * (β * a k)) ?_ ?_
    · intro i
      rw [rot_normSq c' s' (hov i).1 (hou i).1, (hov i).2, (hou i).2]
    · unfold g at hg
      linarith
  refine ⟨_, _, good c s h1, good (-s) c h2, ?_⟩
  rw [hsumvv, hv, hu, vecMulVec_smul_self, vecMulVec_smul_self, hnα, hnβ]

/-- The greedy matching of the paper ("Split the columns into balanced pairs"), abstracted:
`h` are the values `h_j`, `X j = w_j w_j^*`, and `hpair` turns a balanced pair of pieces into
two good columns. -/
lemma pairing (h : Fin d → ℝ) (X : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (P : (Fin d → ℂ) → Prop)
    (hpair : ∀ (j k : Fin d) (α β : ℝ), 0 ≤ α → 0 ≤ β → α * h j + β * h k = 0 →
      0 ≤ α * h j → ∃ b₁ b₂ : Fin d → ℂ, P b₁ ∧ P b₂ ∧
        vecMulVec b₁ (star b₁) + vecMulVec b₂ (star b₂) = (α : ℂ) • X j + (β : ℂ) • X k) :
    ∀ (m : ℕ) (r : Fin d → ℝ), (Finset.univ.filter (fun j => r j ≠ 0)).card = m →
      (∀ j, 0 ≤ r j) → (∀ j, h j = 0 → r j = 0) → ∑ j, r j * h j = 0 →
      ∃ L : List (Fin d → ℂ), (∀ b ∈ L, P b) ∧
        (L.map fun b => vecMulVec b (star b)).sum = ∑ j, (r j : ℂ) • X j ∧
        L.length ≤ 2 * m - 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r hm hr0 hrz hsum
  classical
  by_cases hS : ∀ j, r j = 0
  · refine ⟨[], by simp, ?_, by simp⟩
    simp [hS]
  push Not at hS
  obtain ⟨j₀, hj₀⟩ := hS
  have hne : r j₀ * h j₀ ≠ 0 := mul_ne_zero hj₀ (fun h' => hj₀ (hrz j₀ h'))
  have hexpos : ∃ j, 0 < r j * h j := by
    by_contra hcon
    push Not at hcon
    exact hne ((Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hcon j)).mp hsum j₀
      (Finset.mem_univ _))
  have hexneg : ∃ k, r k * h k < 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hcon j)).mp hsum j₀
      (Finset.mem_univ _))
  obtain ⟨j, hj⟩ := hexpos
  obtain ⟨k, hk⟩ := hexneg
  have hrj : 0 < r j := lt_of_le_of_ne (hr0 j) (fun h' => by rw [← h'] at hj; simp at hj)
  have hrk : 0 < r k := lt_of_le_of_ne (hr0 k) (fun h' => by rw [← h'] at hk; simp at hk)
  have hhj : 0 < h j := pos_of_mul_pos_right hj hrj.le
  have hhk : h k < 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_nonneg hrk.le hcon
    linarith
  have hjk : j ≠ k := by rintro rfl; linarith
  set c := min (r j * h j) (-(r k * h k)) with hc_def
  have hc : 0 < c := lt_min hj (by linarith)
  set α := c / h j with hα_def
  set β := c / (-h k) with hβ_def
  have hα : 0 < α := div_pos hc hhj
  have hβ : 0 < β := div_pos hc (by linarith)
  have hαh : α * h j = c := div_mul_cancel₀ _ hhj.ne'
  have hβh : β * h k = -c := by
    rw [hβ_def, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hhk.ne, mul_one]
  have hαle : α ≤ r j := by
    rw [hα_def, div_le_iff₀ hhj]
    exact min_le_left _ _
  have hβle : β ≤ r k := by
    rw [hβ_def, div_le_iff₀ (by linarith)]
    have := min_le_right (r j * h j) (-(r k * h k))
    linarith
  obtain ⟨b₁, b₂, hb₁, hb₂, hbsum⟩ :=
    hpair j k α β hα.le hβ.le (by rw [hαh, hβh]; ring) (by rw [hαh]; exact hc.le)
  set r' : Fin d → ℝ := fun l => r l - (if l = j then α else 0) - (if l = k then β else 0)
    with hr'_def
  have hr'j : r' j = r j - α := by simp [r', hjk]
  have hr'k : r' k = r k - β := by simp [r', hjk.symm]
  have hr'l : ∀ l, l ≠ j → l ≠ k → r' l = r l := by
    intro l h1 h2
    simp [r', h1, h2]
  have hr'0 : ∀ l, 0 ≤ r' l := by
    intro l
    by_cases h1 : l = j
    · subst h1; rw [hr'j]; linarith
    by_cases h2 : l = k
    · subst h2; rw [hr'k]; linarith
    rw [hr'l l h1 h2]; exact hr0 l
  have hr'z : ∀ l, h l = 0 → r' l = 0 := by
    intro l hl
    by_cases h1 : l = j
    · subst h1; linarith
    by_cases h2 : l = k
    · subst h2; linarith
    rw [hr'l l h1 h2]; exact hrz l hl
  have hr'sum : ∑ l, r' l * h l = 0 := by
    simp only [r', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hsum, hαh, hβh]
    ring
  have hsub : Finset.univ.filter (fun l => r' l ≠ 0) ⊆ Finset.univ.filter (fun l => r l ≠ 0) := by
    intro l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hl
    by_cases h1 : l = j
    · subst h1; exact hrj.ne'
    by_cases h2 : l = k
    · subst h2; exact hrk.ne'
    rwa [hr'l l h1 h2] at hl
  have hcard : (Finset.univ.filter (fun l => r' l ≠ 0)).card < m := by
    rw [← hm]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    rcases min_choice (r j * h j) (-(r k * h k)) with hmin | hmin
    · refine ⟨j, by simp [hrj.ne'], ?_⟩
      have : α = r j := by
        have := hhj.ne'
        rw [hα_def, hc_def, hmin]
        field_simp
      simp [hr'j, this]
    · refine ⟨k, by simp [hrk.ne'], ?_⟩
      have : β = r k := by
        have := hhk.ne
        rw [hβ_def, hc_def, hmin]
        field_simp
      simp [hr'k, this]
  have hm2 : 2 ≤ m := by
    rw [← hm]
    have : ({j, k} : Finset (Fin d)) ⊆ Finset.univ.filter (fun l => r l ≠ 0) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hrj.ne', hrk.ne']
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hjk] at h2
  obtain ⟨L', hL'good, hL'sum, hL'len⟩ := ih _ hcard r' rfl hr'0 hr'z hr'sum
  refine ⟨b₁ :: b₂ :: L', ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact hb₁
    · exact hb₂
    · exact hL'good b hb
  · simp only [List.map_cons, List.sum_cons]
    rw [hL'sum, ← add_assoc, hbsum]
    have : ∀ l, (r l : ℂ) • X l = (r' l : ℂ) • X l + (if l = j then (α : ℂ) • X l else 0) +
        (if l = k then (β : ℂ) • X l else 0) := by
      intro l
      simp only [r', Complex.ofReal_sub]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hjk
      all_goals simp [sub_smul]
    rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    abel
  · simp only [List.length_cons]
    omega

lemma sum_g_eq_zero {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hσ : IsDensity σ)
    {w : Fin d → Fin d → ℂ} (hw : ∑ j, vecMulVec (w j) (star (w j)) = σ) :
    ∑ j, g ρ (overlap ρ σ) (w j) = 0 := by
  simp_rw [g_eq_G]
  rw [← G_sum, hw]
  simp [G, overlap, hσ.trace_eq_one]

lemma good_of_g_eq_zero {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (hE : IsEnsemble ρ p ψ) {t : ℝ} {x : Fin d → ℂ} {a : ℝ}
    (hx : ∀ i, (star (ψ i) ⬝ᵥ x).im = 0 ∧ (star (ψ i) ⬝ᵥ x).re ^ 2 = a)
    (hg : g ρ t x = 0) : Good ψ t x := by
  refine good_of_const hE (K := a) (fun i => ?_) ?_
  · rw [Complex.normSq_apply, (hx i).1, ← (hx i).2]
    ring
  · unfold g at hg
    linarith

/-- All columns (kept ones and rotated pairs) as a list of good columns. -/
lemma exists_good_list {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ} {ψ : ι → Fin d → ℂ}
    (hE : IsEnsemble ρ p ψ) (t : ℝ) {w : Fin d → Fin d → ℂ} {a : Fin d → ℝ}
    (hro : ∀ i j, (star (ψ i) ⬝ᵥ w j).im = 0 ∧ (star (ψ i) ⬝ᵥ w j).re ^ 2 = a j)
    (hsum : ∑ j, g ρ t (w j) = 0) :
    ∃ L : List (Fin d → ℂ), (∀ b ∈ L, Good ψ t b) ∧
      (L.map fun b => vecMulVec b (star b)).sum = ∑ j, vecMulVec (w j) (star (w j)) ∧
      L.length ≤ boundRight d := by
  classical
  set r : Fin d → ℝ := fun j => if g ρ t (w j) = 0 then 0 else 1 with hr_def
  have hr0 : ∀ j, 0 ≤ r j := by intro j; simp only [r]; split_ifs <;> norm_num
  have hrz : ∀ j, g ρ t (w j) = 0 → r j = 0 := by intro j hj; simp [r, hj]
  have hrsum : ∑ j, r j * g ρ t (w j) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [r]
    split_ifs with hj <;> simp [hj]
  obtain ⟨L₁, hL₁good, hL₁sum, hL₁len⟩ :=
    pairing (fun j => g ρ t (w j)) (fun j => vecMulVec (w j) (star (w j))) (Good ψ t)
      (fun j k α β hα hβ hs hp => pair hE t hro j k hα hβ hs hp) _ r rfl hr0 hrz hrsum
  set S := Finset.univ.filter (fun j => g ρ t (w j) = 0) with hS
  refine ⟨L₁ ++ S.toList.map w, ?_, ?_, ?_⟩
  · intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hL₁good b hb
    · rw [List.mem_map] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      rw [Finset.mem_toList, hS, Finset.mem_filter] at hj
      exact good_of_g_eq_zero hE (hro · j) hj.2
  · rw [List.map_append, List.sum_append, hL₁sum, List.map_map, Finset.sum_map_toList, hS,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [r, Function.comp_apply]
    split_ifs <;> simp
  · have hcard : (Finset.univ.filter (fun j => r j ≠ 0)).card +
        S.card = d := by
      have : Finset.univ.filter (fun j => r j ≠ 0) =
          Finset.univ.filter (fun j => ¬ g ρ t (w j) = 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
        split_ifs <;> simp_all
      rw [this, add_comm, hS, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fin]
    rw [List.length_append, List.length_map, Finset.length_toList]
    unfold boundRight
    omega

lemma sum_map_filter_ne_zero (L : List (Fin d → ℂ)) :
    ((L.filter (fun b => b ≠ 0)).map fun b => vecMulVec b (star b)).sum =
      (L.map fun b => vecMulVec b (star b)).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases hb : b = 0
    · simp [hb]
      simpa using ih
    · simp [hb]
      simpa using ih

lemma dot_self_eq (b : Fin d → ℂ) : star b ⬝ᵥ b = (((star b ⬝ᵥ b).re : ℝ) : ℂ) := by
  have h := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg b)).2
  apply Complex.ext <;> simp [← h]

lemma dot_self_re_pos {b : Fin d → ℂ} (hb : b ≠ 0) : 0 < (star b ⬝ᵥ b).re :=
  (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hb)).1

/-- The normalised column `b / ‖b‖`. -/
noncomputable def nrm (b : Fin d → ℂ) : Fin d → ℂ :=
  (((1 / Real.sqrt (star b ⬝ᵥ b).re : ℝ)) : ℂ) • b

lemma normSq_inv_sqrt {q : ℝ} (hq : 0 < q) :
    Complex.normSq (((1 / Real.sqrt q : ℝ)) : ℂ) = 1 / q := by
  rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt hq.le]

omit [Fintype ι] in
lemma ensemble_of_list {ρ σ : Matrix (Fin d) (Fin d) ℂ} {ψ : ι → Fin d → ℂ}
    (hσ : IsDensity σ) (L : List (Fin d → ℂ)) (hgood : ∀ b ∈ L, Good ψ (overlap ρ σ) b)
    (hnz : ∀ b ∈ L, b ≠ 0)
    (hsum : (L.map fun b => vecMulVec b (star b)).sum = σ) :
    IsEnsemble σ (fun k : Fin L.length => (star L[k] ⬝ᵥ L[k]).re) (fun k => nrm L[k]) ∧
      ∀ i (k : Fin L.length), Complex.normSq (star (ψ i) ⬝ᵥ nrm L[k]) = overlap ρ σ := by
  have hσ' : ∑ k : Fin L.length, vecMulVec L[k] (star L[k]) = σ :=
    (Fin.sum_univ_fun_getElem L (fun b => vecMulVec b (star b))).trans hsum
  have hmem : ∀ k : Fin L.length, L[k] ∈ L := fun k => List.getElem_mem _
  have hpos : ∀ k : Fin L.length, 0 < (star L[k] ⬝ᵥ L[k]).re :=
    fun k => dot_self_re_pos (hnz _ (hmem k))
  have hvv : ∀ k : Fin L.length, vecMulVec (nrm L[k]) (star (nrm L[k])) =
      ((1 / (star L[k] ⬝ᵥ L[k]).re : ℝ) : ℂ) • vecMulVec L[k] (star L[k]) := by
    intro k
    rw [nrm, vecMulVec_smul_self, normSq_inv_sqrt (hpos k)]
  refine ⟨⟨hpos, ?_, ?_, ?_⟩, ?_⟩
  · have := congrArg (fun X => (trace X).re) hσ'
    simpa only [trace_sum, Complex.re_sum, trace_vecMulVec_star, hσ.trace_eq_one,
      Complex.one_re] using this
  · intro k
    have hq := hpos k
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, star L[k] ⬝ᵥ L[k] = q := ⟨_, dot_self_eq _⟩
    rw [hqdef, Complex.ofReal_re] at hq
    rw [← trace_vecMulVec_star, hvv k, trace_smul, trace_vecMulVec_star, hqdef,
      Complex.ofReal_re, smul_eq_mul, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hq.ne',
      Complex.ofReal_one]
  · rw [← hσ']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hvv k, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (hpos k).ne',
      Complex.ofReal_one, one_smul]
  · intro i k
    have hq := hpos k
    rw [nrm, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, normSq_inv_sqrt hq,
      hgood _ (hmem k) i]
    field_simp

end SecondEnsembleAux

open SecondEnsembleAux in
/-- **Page 3.** From the real-overlap structure (3) one obtains an unbiased pair of
decompositions, with at most `2d - 2` terms in the second ensemble (for `d ≥ 2`). -/
theorem hasUnbiasedPair_of_realOverlapStructure
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (M : ℕ)
    (h : HasRealOverlapStructure ρ σ M) :
    HasUnbiasedPair ρ σ M (boundRight d) := by
  -- `ρ` enters only through the ensemble `(p, ψ)`; its density-operator property is not needed.
  classical
  obtain ⟨m, p, ψ, w, a, hmM, hE, hσw, -, hro⟩ := h
  obtain ⟨L, hLgood, hLsum, hLlen⟩ :=
    exists_good_list hE (overlap ρ σ) hro (sum_g_eq_zero hσ hσw)
  set L' := L.filter (fun b => b ≠ 0) with hL'
  have hL'good : ∀ b ∈ L', Good ψ (overlap ρ σ) b :=
    fun b hb => hLgood b (List.mem_of_mem_filter hb)
  have hL'nz : ∀ b ∈ L', b ≠ 0 := fun b hb => by simpa using (List.mem_filter.mp hb).2
  have hL'sum : (L'.map fun b => vecMulVec b (star b)).sum = σ := by
    rw [hL', sum_map_filter_ne_zero, hLsum, hσw]
  obtain ⟨hEσ, hunb⟩ := ensemble_of_list hσ L' hL'good hL'nz hL'sum
  exact ⟨m, L'.length, p, ψ, _, _, hmM, (List.length_filter_le _ _).trans hLlen, ⟨hE, hEσ, hunb⟩⟩

end PuseyRudolph
