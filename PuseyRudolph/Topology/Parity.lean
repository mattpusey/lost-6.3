/-
Parity lemma for the "door in, door out" argument: `n + 2` points in general position in an
`n`-dimensional real vector space have an even number (0 or 2) of facets whose convex hull
contains the origin.
-/
import Mathlib

namespace PuseyRudolph

namespace Parity

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- `l` is a vector of barycentric coordinates of the origin with respect to `y`. -/
def IsBary (y : ι → V) (l : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • y i = 0

/-- `m` is an affine dependence of `y`. -/
def InK (y : ι → V) (m : ι → ℝ) : Prop :=
  ∑ i, m i = 0 ∧ ∑ i, m i • y i = 0

lemma mem_convexHull_of_isBary {y : ι → V} {l : ι → ℝ} (hl : IsBary y l) (S : Set ι)
    (hS : ∀ i, i ∉ S → l i = 0) : (0 : V) ∈ convexHull ℝ (y '' S) := by
  classical
  obtain ⟨h0, h1, h2⟩ := hl
  have key : ∑ i ∈ univ.filter (· ∈ S), l i • y i = 0 := by
    rw [Finset.sum_filter_of_ne]
    · exact h2
    · intro i _ hi
      by_contra h
      exact hi (by simp [hS i h])
  have hsum : ∑ i ∈ univ.filter (· ∈ S), l i = 1 := by
    rw [Finset.sum_filter_of_ne]
    · exact h1
    · intro i _ hi
      by_contra h
      exact hi (hS i h)
  rw [← key]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hsum ?_
  intro i hi
  apply subset_convexHull
  exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

lemma exists_isBary_of_mem_convexHull {y : ι → V} (S : Set ι)
    (h : (0 : V) ∈ convexHull ℝ (y '' S)) :
    ∃ l, IsBary y l ∧ ∀ i, i ∉ S → l i = 0 := by
  classical
  let C : Set V := {x | ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    (∀ i, i ∉ S → l i = 0) ∧ ∑ i, l i • y i = x}
  have hsub : y '' S ⊆ C := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨Pi.single j 1, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [h]
    · simp
    · intro i hi
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [this]
    · simp [Pi.single_apply]
  have hconv : Convex ℝ C := by
    rintro _ ⟨l, hl0, hl1, hlS, rfl⟩ _ ⟨m, hm0, hm1, hmS, rfl⟩ a b ha hb hab
    refine ⟨a • l + b • m, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hl0 i
      have := hm0 i
      positivity
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hl1, hm1, hab]
    · intro i hi
      simp [hlS i hi, hmS i hi]
    · simp [Finset.sum_add_distrib, add_smul, mul_smul, ← Finset.smul_sum]
  obtain ⟨l, h0, h1, hS, h2⟩ := convexHull_min hsub hconv h
  exact ⟨l, ⟨h0, h1, h2⟩, hS⟩

lemma exists_inK [FiniteDimensional ℝ V] (hι : Fintype.card ι = Module.finrank ℝ V + 2)
    (y : ι → V) : ∃ m : ι → ℝ, InK y m ∧ m ≠ 0 := by
  classical
  let v : ι → ℝ × V := fun i => (1, y i)
  have hnot : ¬ LinearIndependent ℝ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_prod, Module.finrank_self] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i, hi⟩ := hnot
  refine ⟨g, ⟨?_, ?_⟩, fun h => hi (by simp [h])⟩
  · have := congrArg Prod.fst hg
    simpa [v, Prod.fst_sum] using this
  · have := congrArg Prod.snd hg
    simpa [v, Prod.snd_sum] using this

lemma exists_neg_of_inK {y : ι → V} {m : ι → ℝ} (hm : InK y m) (hne : m ≠ 0) :
    ∃ i, m i < 0 := by
  by_contra h
  push Not at h
  apply hne
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hm.1
  funext i
  exact this i (Finset.mem_univ i)

lemma inK_neg {y : ι → V} {m : ι → ℝ} (hm : InK y m) : InK y (-m) := by
  obtain ⟨h1, h2⟩ := hm
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_neg_distrib, h1]
  · simp [neg_smul, Finset.sum_neg_distrib, h2]

lemma move {y : ι → V} {l m : ι → ℝ} (hl : IsBary y l) (hm : InK y m) (hneg : ∃ i, m i < 0) :
    ∃ t : ℝ, ∃ c, m c < 0 ∧ IsBary y (l + t • m) ∧ (l + t • m) c = 0 := by
  classical
  obtain ⟨h0, h1, h2⟩ := hl
  obtain ⟨k1, k2⟩ := hm
  have hne : (univ.filter (fun i => m i < 0)).Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, by simp [hi]⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ (fun i => l i / (- m i)) hne
  have hc' : m c < 0 := (Finset.mem_filter.1 hc).2
  refine ⟨l c / (- m c), c, hc', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : m i < 0
    · have := hmin i (by simp [hi])
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · push Not at hi
      have : 0 ≤ l c / - m c := div_nonneg (h0 c) (by linarith)
      have := h0 i
      nlinarith
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1, k1]
  · simp [Finset.sum_add_distrib, add_smul, mul_smul, ← Finset.smul_sum, h2, k2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmc : m c ≠ 0 := ne_of_lt hc'
    field_simp
    ring
lemma three {y : ι → V} (hone : ∀ l, IsBary y l → ∀ a b, l a = 0 → l b = 0 → a = b)
    {l1 l2 l3 : ι → ℝ} (h1 : IsBary y l1) (h2 : IsBary y l2) (h3 : IsBary y l3)
    {j1 j2 j3 : ι} (z1 : l1 j1 = 0) (z2 : l2 j2 = 0) (z3 : l3 j3 = 0)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) : False := by
  have pos : ∀ l, IsBary y l → ∀ j k, l j = 0 → j ≠ k → 0 < l k := by
    intro l hl j k hj hjk
    rcases (hl.1 k).lt_or_eq with h | h
    · exact h
    · exact absurd (hone l hl j k hj h.symm) hjk
  have hp : 0 < l2 j1 := pos l2 h2 j2 j1 z2 (Ne.symm h12)
  have hq : 0 < l3 j1 := pos l3 h3 j3 j1 z3 (Ne.symm h13)
  set p := l2 j1
  set q := l3 j1
  set κ : ι → ℝ := q • (l2 - l1) - p • (l3 - l1) with hκdef
  have hκ : InK y κ := by
    obtain ⟨-, a1, a2⟩ := h1
    obtain ⟨-, b1, b2⟩ := h2
    obtain ⟨-, c1, c2⟩ := h3
    refine ⟨?_, ?_⟩
    · simp [κ, Finset.sum_sub_distrib, ← Finset.mul_sum, a1, b1, c1]
    · simp [κ, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, a2, b2, c2]
  have hκj1 : κ j1 = 0 := by
    simp [κ, z1, p, q]
    ring
  by_cases hκ0 : κ = 0
  · have e2 := congrFun hκ0 j2
    have e3 := congrFun hκ0 j3
    simp [κ, z2, z3] at e2 e3
    have a1 := pos l1 h1 j1 j2 z1 h12
    have a2 := pos l3 h3 j3 j2 z3 (Ne.symm h23)
    have a3 := pos l1 h1 j1 j3 z1 h13
    have a4 := pos l2 h2 j2 j3 z2 h23
    nlinarith [mul_pos (mul_pos hp a2) a3, mul_pos (mul_pos hq a4) a1]
  · obtain ⟨i, hi⟩ := exists_neg_of_inK hκ hκ0
    obtain ⟨t, c, hc, hb, hz⟩ := move h1 hκ ⟨i, hi⟩
    have hj1 : (l1 + t • κ) j1 = 0 := by simp [z1, hκj1]
    have := hone _ hb j1 c hj1 hz
    rw [← this, hκj1] at hc
    exact lt_irrefl 0 hc

end Parity

open Parity Finset in
/-- Let `y : ι → V` be `finrank V + 2` vectors such that the origin is not in the convex hull
of the images of any `finrank V` (or fewer) indices. Then the number of indices `j` such that
the origin lies in the convex hull of the other `finrank V + 1` vectors is even
(in fact it is `0` or `2`). -/
theorem even_ncard_zero_facets {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ V + 2) (y : ι → V)
    (hgen : ∀ S : Finset ι, S.card ≤ Module.finrank ℝ V →
      (0 : V) ∉ convexHull ℝ (y '' (S : Set ι))) :
    Even {j : ι | (0 : V) ∈ convexHull ℝ (y '' {i | i ≠ j})}.ncard := by
  classical
  have hone : ∀ l, IsBary y l → ∀ a b, l a = 0 → l b = 0 → a = b := by
    intro l hl a b ha hb
    by_contra hab
    apply hgen ((univ.erase a).erase b)
    · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (mem_univ a), card_univ, hι]
      · omega
      · simp [Ne.symm hab]
    · apply mem_convexHull_of_isBary hl
      intro i hi
      simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, not_and, not_not] at hi
      by_cases hia : i = a
      · rw [hia]; exact ha
      · rw [hi hia]; exact hb
  have hJ : {j : ι | (0 : V) ∈ convexHull ℝ (y '' {i | i ≠ j})} =
      {j | ∃ l, IsBary y l ∧ l j = 0} := by
    ext j
    constructor
    · intro h
      obtain ⟨l, hl, hS⟩ := exists_isBary_of_mem_convexHull _ h
      exact ⟨l, hl, hS j (by simp)⟩
    · rintro ⟨l, hl, hj⟩
      apply mem_convexHull_of_isBary hl
      intro i hi
      simp only [Set.mem_ofPred_eq, not_not] at hi
      rw [hi]
      exact hj
  rw [hJ]
  by_cases hΛ : ∃ l, IsBary y l
  · obtain ⟨l0, hl0⟩ := hΛ
    obtain ⟨m, hm, hm0⟩ := exists_inK hι y
    have hm' : InK y (-m) := inK_neg hm
    obtain ⟨t, a, ha, hba, hza⟩ := move hl0 hm (exists_neg_of_inK hm hm0)
    obtain ⟨t', b, hb, hbb, hzb⟩ := move hl0 hm' (exists_neg_of_inK hm' (neg_ne_zero.2 hm0))
    have hab : a ≠ b := by
      rintro rfl
      simp only [Pi.neg_apply, Left.neg_neg_iff] at hb
      linarith
    have : {j | ∃ l, IsBary y l ∧ l j = 0} = {a, b} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨l, hl, hj⟩
        by_contra hne
        push Not at hne
        exact three hone hba hbb hl hza hzb hj hab (Ne.symm hne.1) (Ne.symm hne.2)
      · rintro (rfl | rfl)
        exacts [⟨_, hba, hza⟩, ⟨_, hbb, hzb⟩]
    rw [this, Set.ncard_pair hab]
    exact even_two
  · have : {j | ∃ l, IsBary y l ∧ l j = 0} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨l, hl, _⟩
      exact hΛ ⟨l, hl⟩
    rw [this, Set.ncard_empty]
    exact ⟨0, rfl⟩

end PuseyRudolph
