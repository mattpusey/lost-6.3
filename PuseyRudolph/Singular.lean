/-
Page 3 of the paper, "Singular states": the limiting argument from positive definite states
to arbitrary density operators.
-/
import PuseyRudolph.Defs

open Matrix Filter Topology
open scoped ComplexOrder

namespace PuseyRudolph

variable {d : ℕ}

namespace Singular

/-- A *padded* ensemble for `ρ`: like `IsEnsemble`, but the weights are only required to be
nonnegative. -/
structure IsPaddedEnsemble {ι : Type*} [Fintype ι] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℝ) (ψ : ι → Fin d → ℂ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1
  unit : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1
  decomp : ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) = ρ

/-- A *padded* unbiased pair: padded ensembles for `ρ` and `σ`, with the unbiasedness condition
only enforced for pairs of indices with both weights positive (stated in a closed form). -/
structure IsPaddedPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℝ) (ψ : ι → Fin d → ℂ) (q : κ → ℝ) (φ : κ → Fin d → ℂ) : Prop where
  left : IsPaddedEnsemble ρ p ψ
  right : IsPaddedEnsemble σ q φ
  unbiased : ∀ i j, p i * q j * (Complex.normSq (star (ψ i) ⬝ᵥ φ j) - overlap ρ σ) = 0

/-- The space of padded data with `M` and `N` terms. -/
abbrev Data (d M N : ℕ) : Type :=
  (Fin M → ℝ) × (Fin M → Fin d → ℂ) × (Fin N → ℝ) × (Fin N → Fin d → ℂ)

/-! ### Padding an unbiased pair -/

lemma isPaddedEnsemble_append {m k : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} {p : Fin m → ℝ}
    {ψ : Fin m → Fin d → ℂ} (h : IsEnsemble ρ p ψ) (e : Fin d → ℂ) (he : star e ⬝ᵥ e = 1) :
    IsPaddedEnsemble ρ (Fin.append p (fun _ : Fin k => (0 : ℝ)))
      (Fin.append ψ (fun _ : Fin k => e)) := by
  refine ⟨fun i => ?_, ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using (h.pos i).le
    · simp
  · simpa [Fin.sum_univ_add] using h.sum_eq_one
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h.unit i
    · simpa using he
  · simpa [Fin.sum_univ_add] using h.decomp

lemma exists_padded_of_hasUnbiasedPair [Nonempty (Fin d)] {M N : ℕ}
    {ρ σ : Matrix (Fin d) (Fin d) ℂ} (h : HasUnbiasedPair ρ σ M N) :
    ∃ x : Data d M N, IsPaddedPair ρ σ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  obtain ⟨m, n, p, ψ, q, φ, hm, hn, hu⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨i₀⟩ := ‹Nonempty (Fin d)›
  set e : Fin d → ℂ := Pi.single i₀ 1
  have he : star e ⬝ᵥ e = 1 := by simp [e]
  refine ⟨(Fin.append p (fun _ : Fin k => (0 : ℝ)), Fin.append ψ (fun _ : Fin k => e),
    Fin.append q (fun _ : Fin l => (0 : ℝ)), Fin.append φ (fun _ : Fin l => e)),
    isPaddedEnsemble_append hu.left e he, isPaddedEnsemble_append hu.right e he, fun i j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [hu.unbiased i j]
    · simp
  · simp

/-! ### Dropping the zero weights -/

lemma sum_restrict {ι β : Type*} [Fintype ι] [AddCommMonoid β] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (f : ι → β) (hf : ∀ i, p i = 0 → f i = 0) :
    ∑ k, f ((Fintype.equivFin {i // 0 < p i}).symm k) = ∑ i, f i := by
  rw [Equiv.sum_comp (Fintype.equivFin {i // 0 < p i}).symm (fun s => f s.1),
    ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p i) f]
  have : ∑ i : {i // ¬ 0 < p i}, f i = 0 :=
    Finset.sum_eq_zero fun i _ => hf _ (le_antisymm (not_lt.1 i.2) (hp _))
  rw [this, add_zero]

lemma isEnsemble_restrict {ι : Type*} [Fintype ι] {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ}
    {ψ : ι → Fin d → ℂ} (h : IsPaddedEnsemble ρ p ψ) :
    IsEnsemble ρ (fun k => p ((Fintype.equivFin {i // 0 < p i}).symm k))
      (fun k => ψ ((Fintype.equivFin {i // 0 < p i}).symm k)) := by
  refine ⟨fun k => ((Fintype.equivFin {i // 0 < p i}).symm k).2, ?_, fun k => h.unit _, ?_⟩
  · exact (sum_restrict p h.nonneg p (fun i hi => hi)).trans h.sum_eq_one
  · exact (sum_restrict p h.nonneg (fun i => (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)))
      (fun i hi => by simp [hi])).trans h.decomp

lemma hasUnbiasedPair_of_padded {M N : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    {p : Fin M → ℝ} {ψ : Fin M → Fin d → ℂ} {q : Fin N → ℝ} {φ : Fin N → Fin d → ℂ}
    (h : IsPaddedPair ρ σ p ψ q φ) : HasUnbiasedPair ρ σ M N := by
  refine ⟨Fintype.card {i // 0 < p i}, Fintype.card {j // 0 < q j}, _, _, _, _,
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin M),
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N),
    ⟨isEnsemble_restrict h.left, isEnsemble_restrict h.right, fun k l => ?_⟩⟩
  have hk := ((Fintype.equivFin {i // 0 < p i}).symm k).2
  have hl := ((Fintype.equivFin {j // 0 < q j}).symm l).2
  have := h.unbiased ((Fintype.equivFin {i // 0 < p i}).symm k).1
    ((Fintype.equivFin {j // 0 < q j}).symm l).1
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hk.ne' hl.ne'))

/-! ### Compactness -/

lemma norm_le_one_of_unit {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) : ‖v‖ ≤ 1 := by
  have hsum : ∑ j, Complex.normSq (v j) = 1 := by
    have : ((∑ j, Complex.normSq (v j) : ℝ) : ℂ) = 1 := by
      rw [← hv]
      simp [dotProduct, Complex.normSq_eq_conj_mul_self]
    exact_mod_cast this
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  have h1 : Complex.normSq (v j) ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ j)
  rw [Complex.normSq_eq_norm_sq] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

lemma norm_weights_le_one {ι : Type*} [Fintype ι] {ρ : Matrix (Fin d) (Fin d) ℂ} {p : ι → ℝ}
    {ψ : ι → Fin d → ℂ} (h : IsPaddedEnsemble ρ p ψ) : ‖p‖ ≤ 1 ∧ ‖ψ‖ ≤ 1 := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_le_one_of_unit (h.unit i)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg i), ← h.sum_eq_one]
  exact Finset.single_le_sum (fun j _ => h.nonneg j) (Finset.mem_univ i)

lemma mem_closedBall_of_padded {M N : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ} {x : Data d M N}
    (h : IsPaddedPair ρ σ x.1 x.2.1 x.2.2.1 x.2.2.2) : x ∈ Metric.closedBall (0 : Data d M N) 1 := by
  rw [mem_closedBall_zero_iff]
  obtain ⟨h1, h2⟩ := norm_weights_le_one h.left
  obtain ⟨h3, h4⟩ := norm_weights_le_one h.right
  exact norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, norm_prod_le_iff.2 ⟨h3, h4⟩⟩⟩

/-! ### Closedness -/

lemma isClosed_paddedEnsemble {ι : Type*} [Fintype ι] :
    IsClosed {z : Matrix (Fin d) (Fin d) ℂ × (ι → ℝ) × (ι → Fin d → ℂ) |
      IsPaddedEnsemble z.1 z.2.1 z.2.2} := by
  have : {z : Matrix (Fin d) (Fin d) ℂ × (ι → ℝ) × (ι → Fin d → ℂ) |
      IsPaddedEnsemble z.1 z.2.1 z.2.2} =
      (⋂ i, {z | 0 ≤ z.2.1 i}) ∩ {z | ∑ i, z.2.1 i = 1} ∩
        (⋂ i, {z | star (z.2.2 i) ⬝ᵥ z.2.2 i = 1}) ∩
        {z | ∑ i, (z.2.1 i : ℂ) • vecMulVec (z.2.2 i) (star (z.2.2 i)) = z.1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [this]
  refine (((isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_eq (by fun_prop) continuous_fst)

lemma isClosed_paddedPair {M N : ℕ} :
    IsClosed {z : (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) × Data d M N |
      IsPaddedPair z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2} := by
  have : {z : (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) × Data d M N |
      IsPaddedPair z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2} =
      (fun z : (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) × Data d M N =>
          (z.1.1, z.2.1, z.2.2.1)) ⁻¹'
          {z | IsPaddedEnsemble z.1 z.2.1 z.2.2} ∩
        (fun z : (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) × Data d M N =>
          (z.1.2, z.2.2.2.1, z.2.2.2.2)) ⁻¹'
          {z | IsPaddedEnsemble z.1 z.2.1 z.2.2} ∩
        ⋂ i, ⋂ j, {z | z.2.1 i * z.2.2.2.1 j *
          (Complex.normSq (star (z.2.2.1 i) ⬝ᵥ z.2.2.2.2 j) - overlap z.1.1 z.1.2) = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [this]
  refine ((isClosed_paddedEnsemble.preimage (by fun_prop)).inter
    (isClosed_paddedEnsemble.preimage (by fun_prop))).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const)
  unfold overlap
  fun_prop

/-! ### The perturbed states -/

/-- The perturbation `(1 - δ) A + δ I / d`. -/
noncomputable def perturb (d : ℕ) (δ : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 - δ : ℝ) : ℂ) • A + ((δ / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

lemma perturb_posDef (hd : 0 < d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensity A) : (perturb d δ A).PosDef := by
  unfold perturb
  refine Matrix.PosDef.posSemidef_add (hA.posSemidef.smul ?_) (Matrix.PosDef.one.smul ?_)
  · exact Complex.zero_le_real.mpr (by linarith)
  · exact Complex.zero_lt_real.mpr (by positivity)

lemma perturb_trace (hd : 0 < d) (δ : ℝ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensity A) :
    (perturb d δ A).trace = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [perturb, trace_add, trace_smul, trace_one, hA.trace_eq_one, Fintype.card_fin,
    smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_natCast]
  field_simp
  ring

lemma continuous_perturb (A : Matrix (Fin d) (Fin d) ℂ) : Continuous fun δ => perturb d δ A := by
  unfold perturb
  fun_prop

lemma perturb_zero (A : Matrix (Fin d) (Fin d) ℂ) : perturb d 0 A = A := by
  simp [perturb]

lemma tendsto_perturb (A : Matrix (Fin d) (Fin d) ℂ) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto (fun k => perturb d (δ k) A) atTop (𝓝 A) := by
  have := ((continuous_perturb A).tendsto 0).comp hδ
  rwa [perturb_zero] at this

end Singular

open Singular

/-- **Singular states.** If every pair of positive definite states has an unbiased pair of
decompositions with at most `M` and `N` terms, then so does every pair of density operators. -/
theorem hasUnbiasedPair_of_forall_posDef (M N : ℕ)
    (h : ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ, ρ.PosDef → ρ.trace = 1 → σ.PosDef → σ.trace = 1 →
      HasUnbiasedPair ρ σ M N)
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    HasUnbiasedPair ρ σ M N := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have := hρ.trace_eq_one
      simp [Matrix.trace] at this
    · exact hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδdef
  have hδpos : ∀ k, 0 < δ k := fun k => by positivity
  have hδle : ∀ k, δ k ≤ 1 := fun k => by
    simp only [hδdef]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : ∀ k, ∃ x : Data d M N,
      IsPaddedPair (perturb d (δ k) ρ) (perturb d (δ k) σ) x.1 x.2.1 x.2.2.1 x.2.2.2 := fun k =>
    exists_padded_of_hasUnbiasedPair
      (h _ _ (perturb_posDef hd (hδpos k) (hδle k) hρ) (perturb_trace hd _ hρ)
        (perturb_posDef hd (hδpos k) (hδle k) hσ) (perturb_trace hd _ hσ))
  choose x hx using hx
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : Data d M N) 1).tendsto_subseq fun k => mem_closedBall_of_padded (hx k)
  have hδφ : Tendsto (δ ∘ φ) atTop (𝓝 0) := hδlim.comp hφ.tendsto_atTop
  have ha : IsPaddedPair ρ σ a.1 a.2.1 a.2.2.1 a.2.2.2 :=
    isClosed_paddedPair.mem_of_tendsto
      (((tendsto_perturb ρ hδφ).prodMk_nhds (tendsto_perturb σ hδφ)).prodMk_nhds hlim)
      (Eventually.of_forall fun k => hx (φ k))
  exact hasUnbiasedPair_of_padded ha

end PuseyRudolph
