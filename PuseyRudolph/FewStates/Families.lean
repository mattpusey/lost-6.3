/-
Companion note `pusey-rudolph-few-states.tex`, Section 1, in terms of families of vectors.

A family `v : ι → ℂ^d` represents the operator `gram v = ∑ i, v i (v i)^*`.  Unitary changes of
the family do not change the operator.  They can be used to make two real quadratic forms
constant along the family (`exists_rotate`), or to make all but two members orthogonal to two
given vectors (`exists_perp`).
-/
import PuseyRudolph.FewStates.Splitting
import PuseyRudolph.SecondEnsemble

open Matrix Module
open scoped ComplexOrder InnerProductSpace ComplexConjugate

namespace PuseyRudolph.FewStates

variable {d : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- The operator `∑ i, v i (v i)^*`. -/
noncomputable def gram (v : ι → Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, vecMulVec (v i) (star (v i))

/-- The squared overlap `|x^* y|²`. -/
noncomputable def ov (x y : Fin d → ℂ) : ℝ := Complex.normSq (star x ⬝ᵥ y)

/-- The squared norm. -/
noncomputable def nsq (x : Fin d → ℂ) : ℝ := (star x ⬝ᵥ x).re

/-- The quadratic form `y ↦ ∑ l, |u l^* y|² - c ‖y‖²`. -/
noncomputable def frm (u : κ → Fin d → ℂ) (c : ℝ) (y : Fin d → ℂ) : ℝ :=
  ∑ l, ov (u l) y - c * nsq y

lemma ov_nonneg (x y : Fin d → ℂ) : 0 ≤ ov x y := Complex.normSq_nonneg _

lemma ov_comm (x y : Fin d → ℂ) : ov x y = ov y x := by
  unfold ov
  rw [SecondEnsembleAux.star_dot_swap y x]
  exact Complex.normSq_conj _

lemma nsq_eq (x : Fin d → ℂ) : star x ⬝ᵥ x = (nsq x : ℂ) := SecondEnsembleAux.dot_self_eq x

lemma nsq_nonneg (x : Fin d → ℂ) : 0 ≤ nsq x :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

lemma nsq_pos {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < nsq x := SecondEnsembleAux.dot_self_re_pos hx

lemma quad_gram (v : ι → Fin d → ℂ) (x : Fin d → ℂ) :
    star x ⬝ᵥ (gram v *ᵥ x) = ((∑ i, ov (v i) x : ℝ) : ℂ) := by
  rw [gram, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SecondEnsembleAux.dot_vecMulVec_mulVec, SecondEnsembleAux.star_dot_swap (v i) x, ov,
    Complex.normSq_eq_conj_mul_self]
  rfl

/-- The sum of the squared overlaps with a family depends only on the operator. -/
lemma sum_ov_congr {v : ι → Fin d → ℂ} {w : κ → Fin d → ℂ} (h : gram v = gram w)
    (x : Fin d → ℂ) : ∑ i, ov (v i) x = ∑ j, ov (w j) x := by
  have := (quad_gram v x).symm.trans ((by rw [h]) : _ = star x ⬝ᵥ (gram w *ᵥ x))
  rw [quad_gram] at this
  exact_mod_cast this

lemma trace_gram (v : ι → Fin d → ℂ) : trace (gram v) = ((∑ i, nsq (v i) : ℝ) : ℂ) := by
  simp only [gram, trace_sum, SecondEnsembleAux.trace_vecMulVec_star, nsq_eq, Complex.ofReal_sum]

lemma sum_nsq_congr {v : ι → Fin d → ℂ} {w : κ → Fin d → ℂ} (h : gram v = gram w) :
    ∑ i, nsq (v i) = ∑ j, nsq (w j) := by
  have := (trace_gram v).symm.trans ((by rw [h]) : _ = trace (gram w))
  rw [trace_gram] at this
  exact_mod_cast this

lemma overlap_gram (x : ι → Fin d → ℂ) (v : κ → Fin d → ℂ) :
    overlap (gram x) (gram v) = ∑ j, ∑ i, ov (x i) (v j) := by
  have h : (gram x * gram v).trace = ((∑ j, ∑ i, ov (x i) (v j) : ℝ) : ℂ) := by
    conv_lhs => rw [gram.eq_def v]
    rw [Matrix.mul_sum, trace_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [SecondEnsembleAux.trace_mul_vecMulVec, quad_gram]
  rw [overlap, h, Complex.ofReal_re]

lemma sum_frm (u : κ → Fin d → ℂ) (c : ℝ) (v : ι → Fin d → ℂ) :
    ∑ i, frm u c (v i) = ∑ i, ∑ l, ov (u l) (v i) - c * ∑ i, nsq (v i) := by
  simp only [frm, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The unitary change of a family given by an orthonormal basis of `ℂ^ι`. -/
noncomputable def rotate (b : ι → EuclideanSpace ℂ ι) (v : ι → Fin d → ℂ) (j : ι) : Fin d → ℂ :=
  ∑ i, b j i • v i

lemma dot_rotate (b : ι → EuclideanSpace ℂ ι) (v : ι → Fin d → ℂ) (x : Fin d → ℂ) (j : ι) :
    star x ⬝ᵥ rotate b v j = ∑ i, b j i * (star x ⬝ᵥ v i) := by
  simp [rotate, dotProduct_sum, dotProduct_smul]

lemma dot_rotate_eq_zero (b : ι → EuclideanSpace ℂ ι) {v : ι → Fin d → ℂ} {x : Fin d → ℂ}
    (h : ∀ i, star x ⬝ᵥ v i = 0) (j : ι) : star x ⬝ᵥ rotate b v j = 0 := by
  simp [dot_rotate, h]

variable [DecidableEq ι]

lemma gram_rotate (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : ι → Fin d → ℂ) :
    gram (rotate b v) = gram v := by
  have hδ : ∀ i k, ∑ j, b j i * conj (b j k) = if i = k then 1 else 0 := by
    intro i k
    have h := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      Pi.single_apply, eq_comm] using h
  ext a c
  simp only [gram, Matrix.sum_apply, vecMulVec_apply, rotate, Finset.sum_apply, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul_sum]
  calc ∑ j, ∑ i, ∑ k, b j i * v i a * (star (b j k) * star (v k c))
      = ∑ i, ∑ k, (∑ j, b j i * conj (b j k)) * (v i a * star (v k c)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def]; ring
    _ = ∑ i, v i a * star (v i c) := by
        simp only [hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Splitting lemma.** After a unitary change of the family, two given real quadratic forms are
constant along it. -/
theorem exists_rotate (v : ι → Fin d → ℂ) (u : κ → Fin d → ℂ) (c : ℝ) (w : μ → Fin d → ℂ)
    (e : ℝ) : ∃ b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), ∀ j,
      frm u c (rotate b v j) = (∑ i, frm u c (v i)) / Fintype.card ι ∧
      frm w e (rotate b v j) = (∑ i, frm w e (v i)) / Fintype.card ι := by
  let Y : Matrix (Fin d) (Fin d) ℂ :=
    (gram u - (c : ℂ) • 1) + Complex.I • (gram w - (e : ℂ) • 1)
  have hY : ∀ y, star y ⬝ᵥ (Y *ᵥ y) = (frm u c y : ℂ) + Complex.I * (frm w e y : ℂ) := by
    intro y
    simp only [Y, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, quad_gram, nsq_eq, frm, smul_eq_mul]
    push_cast; ring
  set m : ℂ := (∑ i, star (v i) ⬝ᵥ (Y *ᵥ v i)) / Fintype.card ι with hm
  let N : Matrix ι ι ℂ := Matrix.of fun i j => star (v i) ⬝ᵥ (Y *ᵥ v j)
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanLin (N - m • 1)
  have hin : ∀ x : EuclideanSpace ℂ ι, ⟪x, T x⟫_ℂ =
      star (∑ i, x i • v i) ⬝ᵥ (Y *ᵥ ∑ i, x i • v i) - m * ⟪x, x⟫_ℂ := by
    intro x
    have h1 : ⟪x, T x⟫_ℂ = ∑ i, star (x i) * ((N - m • 1) *ᵥ x.ofLp) i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * conj (x i) = _
      rw [mul_comm]; rfl
    have h2 : ⟪x, x⟫_ℂ = ∑ i, star (x i) * x i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * conj (x i) = _
      rw [mul_comm]; rfl
    rw [h1, h2]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · simp only [mulVec, N, Matrix.of_apply, star_sum, star_smul, sum_dotProduct,
        smul_dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      change ∑ j, star (v i) ⬝ᵥ (Y *ᵥ v j) * x j = _
      change _ = star (v i) ⬝ᵥ (Y *ᵥ ∑ j, x j • v j)
      rw [Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    · refine Finset.sum_congr rfl fun i _ => by ring
  have htr : LinearMap.trace ℂ _ T = 0 := by
    rw [LinearMap.trace_eq_sum_inner T (EuclideanSpace.basisFun ι ℂ)]
    have h1 : ∀ i, ⟪EuclideanSpace.basisFun ι ℂ i, T (EuclideanSpace.basisFun ι ℂ i)⟫_ℂ =
        star (v i) ⬝ᵥ (Y *ᵥ v i) - m := by
      intro i
      rw [hin]
      simp [ite_smul]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp; simp
  obtain ⟨b, hb⟩ := exists_onb_diag_zero (Fintype.card ι) (EuclideanSpace ℂ ι) (by simp) T htr
  refine ⟨b.reindex (Fintype.equivFin ι).symm, fun j => ?_⟩
  set x := (b.reindex (Fintype.equivFin ι).symm) j with hx
  have hx0 : ⟪x, T x⟫_ℂ = 0 := by rw [hx]; simpa using hb _
  have hxx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (b.reindex (Fintype.equivFin ι).symm).orthonormal.1 j]; simp
  rw [hin, hxx, mul_one, sub_eq_zero, hY] at hx0
  have hm' : m = ((∑ i, frm u c (v i)) / Fintype.card ι : ℝ) +
      Complex.I * ((∑ i, frm w e (v i)) / Fintype.card ι : ℝ) := by
    rw [hm]; simp only [hY, Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; ring
  rw [hm'] at hx0
  have hre := congrArg Complex.re hx0
  have him := congrArg Complex.im hx0
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  constructor
  · simpa [rotate, hx] using hre
  · simpa [rotate, hx] using him

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ] in
/-- After a unitary change of the family, all members but the first two are orthogonal to two
given vectors. -/
theorem exists_perp (m : ℕ) (v : Fin 2 ⊕ Fin m → Fin d → ℂ) (x : Fin 2 → Fin d → ℂ) :
    ∃ b : OrthonormalBasis (Fin 2 ⊕ Fin m) ℂ (EuclideanSpace ℂ (Fin 2 ⊕ Fin m)),
      ∀ a k, star (x a) ⬝ᵥ rotate b v (Sum.inr k) = 0 := by
  let r : Fin 2 → EuclideanSpace ℂ (Fin 2 ⊕ Fin m) :=
    fun a => WithLp.toLp 2 fun i => conj (star (x a) ⬝ᵥ v i)
  let f : Fin (2 + m) → EuclideanSpace ℂ (Fin 2 ⊕ Fin m) :=
    fun i => Sum.elim r (fun _ => 0) (finSumFinEquiv.symm i)
  have hcard : finrank ℂ (EuclideanSpace ℂ (Fin 2 ⊕ Fin m)) = Fintype.card (Fin (2 + m)) := by
    simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
  refine ⟨b.reindex finSumFinEquiv.symm, fun a k => ?_⟩
  have hlt : Fin.castAdd m a < Fin.natAdd 2 k := by
    rw [Fin.lt_def]; simp; omega
  have h0 : ⟪b (Fin.natAdd 2 k), f (Fin.castAdd m a)⟫_ℂ = 0 :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard f hlt
  have hf : f (Fin.castAdd m a) = r a := by simp [f]
  rw [hf] at h0
  rw [dot_rotate]
  have h1 := congrArg conj h0
  rw [inner_conj_symm, map_zero] at h1
  rw [← h1]
  simp [r, PiLp.inner_apply]

end PuseyRudolph.FewStates
