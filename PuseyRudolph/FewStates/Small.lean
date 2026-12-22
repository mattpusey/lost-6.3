/-
Companion note `pusey-rudolph-few-states.tex`, Sections 2 and 3: unbiased decompositions with
few states when `ρ` has rank at most three.  The proof does not use the topological theorem.
-/
import PuseyRudolph.FewStates.Families
import PuseyRudolph.Counterexample

open Matrix Module
open scoped ComplexOrder InnerProductSpace ComplexConjugate

namespace PuseyRudolph.FewStates

variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ### From vectors to ensembles and back -/

lemma sum_subtype_of_ne_zero {M : Type} [AddCommMonoid M] {P : ι → Prop} [DecidablePred P]
    (F : ι → M) (h : ∀ i, ¬ P i → F i = 0) : ∑ i : {i // P i}, F i = ∑ i, F i := by
  rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (f := F) (p := P) |>.trans
    (Finset.sum_filter_of_ne fun i _ hi => by
      by_contra hP
      exact hi (h i hP))]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma nrm_normSq {x : Fin d → ℂ} (hx : 0 < nsq x) :
    Complex.normSq (((1 / Real.sqrt (star x ⬝ᵥ x).re : ℝ)) : ℂ) = 1 / nsq x :=
  SecondEnsembleAux.normSq_inv_sqrt hx

lemma ensemble_of_family {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ) {x : ι → Fin d → ℂ}
    (hx : gram x = ρ) : IsEnsemble ρ (fun i : {i // x i ≠ 0} => nsq (x i))
      (fun i => SecondEnsembleAux.nrm (x i)) := by
  classical
  have hzero : ∀ i, ¬ x i ≠ 0 → vecMulVec (x i) (star (x i)) = 0 := by
    intro i hi; rw [not_not.mp hi]; ext; simp [vecMulVec_apply]
  have hvv : ∀ i : {i // x i ≠ 0},
      vecMulVec (SecondEnsembleAux.nrm (x i)) (star (SecondEnsembleAux.nrm (x i))) =
      ((1 / nsq (x i) : ℝ) : ℂ) • vecMulVec (x i) (star (x i)) := fun i => by
    rw [SecondEnsembleAux.nrm, SecondEnsembleAux.vecMulVec_smul_self,
      nrm_normSq (nsq_pos i.2)]
  refine ⟨fun i => nsq_pos i.2, ?_, fun i => ?_, ?_⟩
  · have h1 : ∑ i : {i // x i ≠ 0}, nsq (x i) = ∑ i, nsq (x i) :=
      sum_subtype_of_ne_zero (fun i => nsq (x i)) (fun i hi => by simp [nsq, not_not.mp hi])
    have h2 := trace_gram x
    rw [hx, hρ.trace_eq_one] at h2
    rw [h1]; exact_mod_cast h2.symm
  · rw [← SecondEnsembleAux.trace_vecMulVec_star, hvv, trace_smul,
      SecondEnsembleAux.trace_vecMulVec_star, nsq_eq, smul_eq_mul, ← Complex.ofReal_mul,
      one_div, inv_mul_cancel₀ (nsq_pos i.2).ne', Complex.ofReal_one]
  · rw [← hx, gram]
    have : ∀ i : {i // x i ≠ 0}, ((nsq (x i) : ℝ) : ℂ) •
        vecMulVec (SecondEnsembleAux.nrm (x i)) (star (SecondEnsembleAux.nrm (x i))) =
        vecMulVec (x i) (star (x i)) := fun i => by
      rw [hvv, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (nsq_pos i.2).ne',
        Complex.ofReal_one, one_smul]
    rw [Finset.sum_congr rfl fun i _ => this i]
    exact sum_subtype_of_ne_zero (fun i => vecMulVec (x i) (star (x i))) hzero

/-- Families of vectors with the unbiased property give an unbiased pair of ensembles
(equation (1) of the note). -/
theorem hasUnbiasedPair_of_families {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) {x : ι → Fin d → ℂ} {y : κ → Fin d → ℂ} (hx : gram x = ρ)
    (hy : gram y = σ) (h : ∀ i j, ov (x i) (y j) = overlap ρ σ * (nsq (x i) * nsq (y j))) :
    HasUnbiasedPair ρ σ (Fintype.card ι) (Fintype.card κ) := by
  classical
  let e := (Fintype.equivFin {i // x i ≠ 0}).symm
  let f := (Fintype.equivFin {j // y j ≠ 0}).symm
  refine ⟨_, _, _, _, _, _, Fintype.card_subtype_le _, Fintype.card_subtype_le _,
    (ensemble_of_family hρ hx).comp_equiv e, (ensemble_of_family hσ hy).comp_equiv f, ?_⟩
  intro i j
  have hi := nsq_pos (e i).2
  have hj := nsq_pos (f j).2
  have h1 := h (e i) (f j)
  simp only [Function.comp_apply, SecondEnsembleAux.nrm, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  rw [nrm_normSq hi, nrm_normSq hj]
  change 1 / nsq _ * (1 / nsq _ * ov _ _) = _
  rw [h1]; field_simp

/-- A positive semidefinite matrix of rank at most `n` is a sum of `n` operators `v v^*`. -/
theorem exists_family_of_rank_le {ρ : Matrix (Fin d) (Fin d) ℂ} (h : ρ.PosSemidef) {n : ℕ}
    (hn : ρ.rank ≤ n) : ∃ v : Fin n → Fin d → ℂ, gram v = ρ := by
  classical
  let w : Fin d → Fin d → ℂ := fun i =>
    ((Real.sqrt (h.1.eigenvalues i) : ℝ) : ℂ) • (h.1.eigenvectorBasis i).ofLp
  have hw : gram w = ρ := by
    conv_rhs => rw [h.1.spectral_theorem]
    ext a b
    simp only [gram, w, Matrix.sum_apply, SecondEnsembleAux.vecMulVec_smul_self,
      Matrix.smul_apply, Complex.normSq_ofReal,
      Real.mul_self_sqrt (h.eigenvalues_nonneg _), vecMulVec_apply, smul_eq_mul,
      Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.star_def, Complex.coe_algebraMap]
    ring
  have hcard : Fintype.card {i // h.1.eigenvalues i ≠ 0} ≤ Fintype.card (Fin n) := by
    rw [← h.1.rank_eq_card_non_zero_eigs, Fintype.card_fin]; exact hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend f (fun i => w i) 0, Eq.trans ?_ hw⟩
  have h1 : ∑ i : {i // h.1.eigenvalues i ≠ 0}, vecMulVec (w i) (star (w i)) = gram w :=
    sum_subtype_of_ne_zero (fun i => vecMulVec (w i) (star (w i))) (fun i hi => by
      ext a b; simp [w, not_not.mp hi, vecMulVec_apply])
  rw [← h1]
  symm
  refine Finset.sum_of_injOn f f.injective.injOn (by simp) ?_ ?_
  · intro k _ hk
    have : ¬ ∃ i, f i = k := by simpa using hk
    rw [Function.extend_apply' _ _ _ this]
    ext a b; simp [vecMulVec_apply]
  · intro i _
    rw [f.injective.extend_apply]

lemma overlap_comm (ρ σ : Matrix (Fin d) (Fin d) ℂ) : overlap ρ σ = overlap σ ρ := by
  unfold overlap; rw [Matrix.trace_mul_comm]

lemma sum_nsq_eq_one {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ) {x : ι → Fin d → ℂ}
    (hx : gram x = ρ) : ∑ i, nsq (x i) = 1 := by
  have h2 := trace_gram x
  rw [hx, hρ.trace_eq_one] at h2
  exact_mod_cast h2.symm

/-- Step 1: a decomposition of `ρ` into members with `x^* σ x = t ‖x‖²`. -/
lemma exists_balanced [DecidableEq ι] {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ)
    {x0 : ι → Fin d → ℂ} (hx0 : gram x0 = ρ) {v : κ → Fin d → ℂ} (hv : gram v = σ) :
    ∃ x : ι → Fin d → ℂ, gram x = ρ ∧
      ∀ i, ∑ l, ov (x i) (v l) = overlap ρ σ * nsq (x i) := by
  obtain ⟨b, hb⟩ := exists_rotate x0 v (overlap ρ σ) (fun _ : Empty => 0) 0
  refine ⟨rotate b x0, (gram_rotate b x0).trans hx0, fun i => ?_⟩
  have h1 := (hb i).1
  rw [sum_frm, ← overlap_gram, sum_nsq_eq_one hρ hx0, hv, hx0, overlap_comm σ ρ, mul_one,
    sub_self, zero_div, frm, sub_eq_zero] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun l _ => ov_comm _ _

/-! ### Rank at most two -/

/-- **Rank two.** If `ρ` has rank at most two, there is an unbiased pair with exactly the
minimal numbers `rank ρ` and `rank σ` of members. -/
theorem hasUnbiasedPair_of_rank_le_two {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (h2 : ρ.rank ≤ 2) : HasUnbiasedPair ρ σ ρ.rank σ.rank := by
  obtain ⟨x0, hx0⟩ := exists_family_of_rank_le hρ.posSemidef le_rfl
  obtain ⟨v, hv⟩ := exists_family_of_rank_le hσ.posSemidef le_rfl
  obtain ⟨x, hx, hxv⟩ := exists_balanced hρ hx0 hv
  -- the at most two conditions
  have hidx : ∃ i0 i1 : Fin ρ.rank, ∀ i, i = i0 ∨ i = i1 := by
    have hpos : 0 < ρ.rank := by
      by_contra h0
      have hr : IsEmpty (Fin ρ.rank) := by
        rw [Nat.eq_zero_of_not_pos h0]; infer_instance
      have := sum_nsq_eq_one hρ hx
      simp at this
    refine ⟨⟨0, hpos⟩, ⟨ρ.rank - 1, by omega⟩, fun i => ?_⟩
    simp only [Fin.ext_iff]; omega
  obtain ⟨i0, i1, hi⟩ := hidx
  obtain ⟨b, hb⟩ := exists_rotate v (fun _ : Unit => x i0) (overlap ρ σ * nsq (x i0))
    (fun _ : Unit => x i1) (overlap ρ σ * nsq (x i1))
  have hsum : ∀ i, ∑ j, frm (fun _ : Unit => x i) (overlap ρ σ * nsq (x i)) (v j) = 0 := by
    intro i
    rw [sum_frm, sum_nsq_eq_one hσ hv]
    simp [hxv i]
  have key := hasUnbiasedPair_of_families hρ hσ hx ((gram_rotate b v).trans hv) (fun i j => by
    rcases hi i with rfl | rfl
    · have h1 := (hb j).1
      rw [hsum, zero_div, frm, sub_eq_zero] at h1
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1
      rw [h1, mul_assoc]
    · have h1 := (hb j).2
      rw [hsum, zero_div, frm, sub_eq_zero] at h1
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1
      rw [h1, mul_assoc])
  simpa using key

/-! ### Rank three -/

lemma halves {S R : ℝ} {k : ℕ} (h : S + R = 0) (hk : k = 0 → R = 0) :
    S / 2 + k * (R / (2 * k : ℕ)) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have := hk rfl
    have : S = 0 := by linarith
    simp [this]
  · have : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; linarith

lemma scale_eq {B t T n0 n1 s : ℝ} (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1)
    (h : B * (t * T * n0) + B * (t * T * n1) = t * (n0 + n1) * s) {n : ℝ}
    (hn : n = n0 ∨ n = n1) : B * (t * T * n) = t * (n * s) := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hN : n0 + n1 = 0
  · have h0 : n = 0 := by rcases hn with rfl | rfl <;> linarith
    simp [h0]
  · have : B * T = s := by
      have h1 : t * (n0 + n1) * (B * T - s) = 0 := by linear_combination h
      have := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ht hN)
      linarith
    rw [← this]; ring

/-- **Rank three.** If `ρ` has rank at most three and `σ` has rank at most `2k + 2`, there is an
unbiased pair with at most `3` and `2k + 2` members. -/
theorem hasUnbiasedPair_of_rank_le_three {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (h3 : ρ.rank ≤ 3) {k : ℕ} (hk : σ.rank ≤ 2 * (k + 1)) :
    HasUnbiasedPair ρ σ 3 (2 * (k + 1)) := by
  classical
  set t := overlap ρ σ with ht
  -- Step 1
  obtain ⟨x0, hx0⟩ := exists_family_of_rank_le hρ.posSemidef h3
  obtain ⟨v00, hv00⟩ := exists_family_of_rank_le hσ.posSemidef hk
  let eidx : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) :=
    finSumFinEquiv.trans (finCongr (by ring))
  let v0 : Fin 2 ⊕ Fin (2 * k) → Fin d → ℂ := v00 ∘ eidx
  have hv0 : gram v0 = σ := by
    rw [← hv00]; exact eidx.sum_comp (fun i => vecMulVec (v00 i) (star (v00 i)))
  obtain ⟨x, hx, hxv⟩ := exists_balanced hρ hx0 hv0
  let x12 : Fin 2 → Fin d → ℂ := fun a => x a.castSucc
  let N : ℝ := ∑ a, nsq (x12 a)
  have hx12 : ∀ a, ∑ l, ov (x12 a) (v0 l) = t * nsq (x12 a) := fun a => hxv _
  -- Step 2: make all but two vectors orthogonal to `x 0`, `x 1`
  obtain ⟨b, hb⟩ := exists_perp (2 * k) v0 x12
  let v1 := rotate b v0
  have hv1 : gram v1 = σ := (gram_rotate b v0).trans hv0
  let p : Fin 2 → Fin d → ℂ := fun a => v1 (Sum.inl a)
  let q : Fin 2 × Fin k → Fin d → ℂ := fun z => v1 (Sum.inr (finProdFinEquiv z))
  have hpq : ∀ {M : Type} [AddCommMonoid M] (F : (Fin d → ℂ) → M),
      ∑ i, F (v1 i) = ∑ a, F (p a) + ∑ z, F (q z) := by
    intro M _ F
    rw [Fintype.sum_sum_type]
    congr 1
    exact (finProdFinEquiv.sum_comp (fun i => F (v1 (Sum.inr i)))).symm
  let fA := frm x12 (t * N)
  let fB := frm (fun _ : Unit => x 2) (t * nsq (x 2))
  have hsA : ∑ a, fA (p a) + ∑ z, fA (q z) = 0 := by
    rw [← hpq fA, sum_frm, Finset.sum_comm, sum_nsq_eq_one hσ hv1]
    have : ∀ a, ∑ i, ov (x12 a) (v1 i) = t * nsq (x12 a) := fun a => by
      rw [← hx12 a]
      simp only [ov_comm (x12 a)]
      exact sum_ov_congr (hv1.trans hv0.symm) _
    simp only [this, ← Finset.mul_sum, N]; ring
  have hsB : ∑ a, fB (p a) + ∑ z, fB (q z) = 0 := by
    rw [← hpq fB, sum_frm, Finset.sum_comm, sum_nsq_eq_one hσ hv1]
    have : ∑ i, ov (x 2) (v1 i) = t * nsq (x 2) := by
      rw [← hxv 2]
      simp only [ov_comm (x 2)]
      exact sum_ov_congr (hv1.trans hv0.symm) _
    simp [this]
  obtain ⟨b1, hb1⟩ := exists_rotate p x12 (t * N) (fun _ : Unit => x 2) (t * nsq (x 2))
  obtain ⟨b2, hb2⟩ := exists_rotate q x12 (t * N) (fun _ : Unit => x 2) (t * nsq (x 2))
  let p' := rotate b1 p
  let q' := rotate b2 q
  have hq' : ∀ a z, star (x12 a) ⬝ᵥ q' z = 0 := fun a z =>
    dot_rotate_eq_zero b2 (fun z => hb a _) z
  -- the two halves of `σ`
  let c : Fin 2 → Option (Fin k) → Fin d → ℂ := fun a o => o.elim (p' a) (fun j => q' (a, j))
  let T : Fin 2 → ℝ := fun a => ∑ o, nsq (c a o)
  have hempty : ∀ F : (Fin d → ℂ) → ℝ, k = 0 → ∑ z, F (q z) = 0 := by
    rintro F rfl; simp
  have hcA : ∀ a, ∑ o, fA (c a o) = 0 := by
    intro a
    rw [Fintype.sum_option]
    simp only [c, Option.elim_none, Option.elim_some, p', q', fA, (hb1 _).1, (hb2 _).1]
    simpa using halves hsA (hempty fA)
  have hcB : ∀ a, ∑ o, fB (c a o) = 0 := by
    intro a
    rw [Fintype.sum_option]
    simp only [c, Option.elim_none, Option.elim_some, p', q', fB, (hb1 _).2, (hb2 _).2]
    simpa using halves hsB (hempty fB)
  let C : Fin 2 × Option (Fin k) → Fin d → ℂ := fun z => c z.1 z.2
  have hC : gram C = σ := by
    rw [← hv1, gram, gram, hpq (fun y => vecMulVec y (star y)), Fintype.sum_prod_type]
    have h1 := gram_rotate b1 p
    have h2 := gram_rotate b2 q
    simp only [gram] at h1 h2
    rw [← h1, ← h2, Fintype.sum_prod_type (f := fun z => vecMulVec (rotate b2 q z) _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_option]
    rfl
  have hT : T 0 + T 1 = 1 := by
    have := sum_nsq_eq_one hσ hC
    rwa [Fintype.sum_prod_type, Fin.sum_univ_two] at this
  have hrho' : ∀ a, ∑ o, ∑ e, ov (x12 e) (c a o) = t * N * T a := by
    intro a
    have := hcA a
    simp only [fA] at this
    rw [sum_frm] at this
    linarith
  -- Step 3: the two other members of `ρ`
  obtain ⟨b3, hb3⟩ := exists_rotate x12 v0 t (c 0) (t * T 0)
  let x' := rotate b3 x12
  have hx' : gram x' = gram x12 := gram_rotate b3 x12
  have hx1 : ∀ e, ∑ l, ov (v0 l) (x' e) = t * nsq (x' e) := by
    intro e
    have h1 := (hb3 e).1
    have h0 : ∑ i, frm v0 t (x12 i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [frm, ← hx12 i, sub_eq_zero]
      exact Finset.sum_congr rfl fun l _ => ov_comm _ _
    rw [h0, zero_div, frm, sub_eq_zero] at h1
    exact h1
  have hx2 : ∀ e, ∑ o, ov (c 0 o) (x' e) = t * T 0 * nsq (x' e) := by
    intro e
    have h1 := (hb3 e).2
    have h0 : ∑ i, frm (c 0) (t * T 0) (x12 i) = 0 := by
      rw [sum_frm, Finset.sum_comm, sub_eq_zero]
      simp only [ov_comm (c 0 _)]
      rw [hrho' 0]; ring
    rw [h0, zero_div, frm, sub_eq_zero] at h1
    exact h1
  have hx3 : ∀ a e, ∑ o, ov (c a o) (x' e) = t * T a * nsq (x' e) := by
    intro a e
    have h1 := sum_ov_congr (hC.trans hv0.symm) (x' e)
    rw [hx1, Fintype.sum_prod_type, Fin.sum_univ_two] at h1
    have h2 := hx2 e
    match a with
    | 0 => exact h2
    | 1 =>
      have h3 : T 1 = 1 - T 0 := by linarith
      rw [h3]; simp only [C] at h1; linear_combination h1 - h2
  have hperp' : ∀ e z, star (x' e) ⬝ᵥ q' z = 0 := by
    intro e z
    rw [SecondEnsembleAux.star_dot_swap (q' z) (x' e)]
    rw [dot_rotate_eq_zero b3 (fun i => by
      rw [SecondEnsembleAux.star_dot_swap (x12 i) (q' z), hq' i z, star_zero]) e, star_zero]
  have hpure : ∀ a e, ov (x' e) (p' a) = t * T a * nsq (x' e) := by
    intro a e
    have h1 := hx3 a e
    rw [Fintype.sum_option] at h1
    have h2 : ∀ j, ov (c a (some j)) (x' e) = 0 := by
      intro j; rw [ov_comm]; simp [c, ov, hperp']
    simp only [h2, Finset.sum_const_zero, add_zero] at h1
    rw [ov_comm]; exact h1
  -- Step 4: the members of `σ`
  choose b4 hb4 using fun a => exists_rotate (c a) x12 (t * N) (fun _ : Unit => x 2)
    (t * nsq (x 2))
  let y : Fin 2 × Option (Fin k) → Fin d → ℂ := fun z => rotate (b4 z.1) (c z.1) z.2
  have hy : gram y = σ := by
    rw [← hC, gram, gram, Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => gram_rotate (b4 a) (c a)
  have hyA : ∀ z, ∑ e, ov (x' e) (y z) = t * N * nsq (y z) := by
    intro z
    have h1 := (hb4 z.1 z.2).1
    change _ = (∑ o, fA (c z.1 o)) / _ at h1
    rw [hcA, zero_div, frm, sub_eq_zero] at h1
    rw [← sum_ov_congr hx'.symm]; exact h1
  have hyB : ∀ z, ov (x 2) (y z) = t * nsq (x 2) * nsq (y z) := by
    intro z
    have h1 := (hb4 z.1 z.2).2
    change _ = (∑ o, fB (c z.1 o)) / _ at h1
    rw [hcB, zero_div, frm, sub_eq_zero] at h1
    simpa using h1
  have hyx : ∀ z e, ov (x' e) (y z) =
      Complex.normSq (b4 z.1 z.2 none) * (t * T z.1 * nsq (x' e)) := by
    intro z e
    rw [← hpure z.1 e, ov, dot_rotate, Fintype.sum_option]
    have h2 : ∀ j, star (x' e) ⬝ᵥ c z.1 (some j) = 0 := fun j => hperp' e _
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero, Complex.normSq_mul]
    rfl
  have hyu : ∀ e z, ov (x' e) (y z) = t * (nsq (x' e) * nsq (y z)) := by
    intro e z
    have h1 := hyA z
    rw [Fin.sum_univ_two, hyx, hyx, show N = nsq (x' 0) + nsq (x' 1) from by
      rw [← Fin.sum_univ_two (fun e => nsq (x' e))]; exact (sum_nsq_congr hx').symm] at h1
    rw [hyx]
    refine scale_eq (nsq_nonneg _) (nsq_nonneg _) h1 ?_
    match e with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  -- assembly
  let X : Fin 2 ⊕ Unit → Fin d → ℂ := Sum.elim x' (fun _ => x 2)
  have hX : gram X = ρ := by
    rw [← hx, gram, Fintype.sum_sum_type]
    have h1 : ∑ a, vecMulVec (x' a) (star (x' a)) = gram x12 := hx'
    simp only [X, Sum.elim_inl, Sum.elim_inr]
    rw [h1, gram, gram, Fin.sum_univ_castSucc (n := 2)]
    simp [x12]
  have key := hasUnbiasedPair_of_families hρ hσ hX hy (fun i z => by
    rcases i with e | _
    · exact hyu e z
    · simpa [X, mul_assoc] using hyB z)
  simpa using key

/-- Two states on `ℂ^3` always admit an unbiased pair with `3 + 4` members.  By
`PuseyRudolph.FewStates.seven_le` the total `7` cannot be improved. -/
theorem hasUnbiasedPair_three_four {ρ σ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : HasUnbiasedPair ρ σ 3 4 :=
  hasUnbiasedPair_of_rank_le_three hρ hσ (k := 1)
    ((rank_le_width ρ)) ((rank_le_width σ).trans (by norm_num))

/-- **The rank-three theorem on `ℂ^3`, fully unfolded.** Let `ρ, σ` be density operators on `ℂ^3`.
There are ensembles `ρ = ∑ i, p i • ψ i (ψ i)^*` with at most three members and
`σ = ∑ j, q j • φ j (φ j)^*` with at most four members (positive weights summing to one, unit
vectors) such that `|ψ_i^* φ_j|^2 = tr(ρσ)` for all `i, j`. -/
theorem exists_unbiased_decompositions_three_four (ρ σ : Matrix (Fin 3) (Fin 3) ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    ∃ (m n : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Fin 3 → ℂ) (q : Fin n → ℝ) (φ : Fin n → Fin 3 → ℂ),
      m ≤ 3 ∧ n ≤ 4 ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
      ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) = ρ ∧
      (∀ j, 0 < q j) ∧ ∑ j, q j = 1 ∧ (∀ j, star (φ j) ⬝ᵥ φ j = 1) ∧
      ∑ j, (q j : ℂ) • vecMulVec (φ j) (star (φ j)) = σ ∧
      ∀ i j, Complex.normSq (star (ψ i) ⬝ᵥ φ j) = ((ρ * σ).trace).re := by
  obtain ⟨m, n, p, ψ, q, φ, hm, hn, h⟩ := hasUnbiasedPair_three_four ⟨hρ, hρ1⟩ ⟨hσ, hσ1⟩
  exact ⟨m, n, p, ψ, q, φ, hm, hn, h.left.pos, h.left.sum_eq_one, h.left.unit, h.left.decomp,
    h.right.pos, h.right.sum_eq_one, h.right.unit, h.right.decomp, h.unbiased⟩

end PuseyRudolph.FewStates
