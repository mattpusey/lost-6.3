/-
Auxiliary material for page 2 of the paper ("Choosing the basis and the signs together"):
nearest-point projection (in Frobenius norm) onto the convex hull of finitely many real
matrices, its characterisation by the variational inequality, uniqueness, and continuous
dependence on the generating points.
-/
import Mathlib

open Matrix Filter Topology

namespace PuseyRudolph
namespace SignLemmaAux

section Inner

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius inner product of real matrices. -/
def finner (X Y : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

lemma finner_comm (X Y : Matrix m n ℝ) : finner X Y = finner Y X := by
  simp only [finner, mul_comm]

lemma finner_add_left (X Y Z : Matrix m n ℝ) : finner (X + Y) Z = finner X Z + finner Y Z := by
  simp only [finner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma finner_sub_left (X Y Z : Matrix m n ℝ) : finner (X - Y) Z = finner X Z - finner Y Z := by
  simp only [finner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma finner_smul_left (c : ℝ) (X Y : Matrix m n ℝ) : finner (c • X) Y = c * finner X Y := by
  simp only [finner, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma finner_neg_left (X Y : Matrix m n ℝ) : finner (-X) Y = -finner X Y := by
  simp only [finner, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma finner_add_right (X Y Z : Matrix m n ℝ) : finner X (Y + Z) = finner X Y + finner X Z := by
  rw [finner_comm, finner_add_left, finner_comm Y, finner_comm Z]

lemma finner_sub_right (X Y Z : Matrix m n ℝ) : finner X (Y - Z) = finner X Y - finner X Z := by
  rw [finner_comm, finner_sub_left, finner_comm Y, finner_comm Z]

lemma finner_smul_right (c : ℝ) (X Y : Matrix m n ℝ) : finner X (c • Y) = c * finner X Y := by
  rw [finner_comm, finner_smul_left, finner_comm]

lemma finner_sum_right {ι : Type*} (s : Finset ι) (X : Matrix m n ℝ) (Y : ι → Matrix m n ℝ) :
    finner X (∑ k ∈ s, Y k) = ∑ k ∈ s, finner X (Y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, finner_add_right, ih]

lemma finner_self_nonneg (X : Matrix m n ℝ) : 0 ≤ finner X X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma sq_le_finner_self (X : Matrix m n ℝ) (i : m) (j : n) : X i j ^ 2 ≤ finner X X := by
  unfold finner
  calc X i j ^ 2 = X i j * X i j := sq _
    _ ≤ ∑ j', X i j' * X i j' :=
        Finset.single_le_sum (f := fun j' => X i j' * X i j') (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', X i' j' * X i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', X i' j' * X i' j')
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma eq_zero_of_finner_self_le {X : Matrix m n ℝ} (h : finner X X ≤ 0) : X = 0 := by
  ext i j
  have h1 := sq_le_finner_self X i j
  have h2 : X i j ^ 2 = 0 := le_antisymm (h1.trans h) (sq_nonneg _)
  simpa using h2

lemma finner_add_self (X Z : Matrix m n ℝ) :
    finner (X + Z) (X + Z) = finner X X + 2 * finner X Z + finner Z Z := by
  rw [finner_add_left, finner_add_right, finner_add_right, finner_comm Z X]
  ring

lemma finner_add_smul_self (X Z : Matrix m n ℝ) (h : ℝ) :
    finner (X + h • Z) (X + h • Z) = finner X X + 2 * h * finner X Z + h ^ 2 * finner Z Z := by
  rw [finner_add_self, finner_smul_right, finner_smul_left, finner_smul_right]
  ring

lemma continuous_finner {X : Type*} [TopologicalSpace X] {f g : X → Matrix m n ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => finner (f x) (g x) := by
  unfold finner
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hf.matrix_elem i j).mul (hg.matrix_elem i j)

end Inner

section Simplex

/-- The standard simplex of probability vectors on a finite type. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}

lemma isCompact_simplex (ι : Type*) [Fintype ι] : IsCompact (simplex ι) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {c : ι → ℝ | ∀ i, 0 ≤ c i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {c : ι → ℝ | ∑ i, c i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · intro c hc
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro i
    refine ⟨hc.1 i, ?_⟩
    rw [← hc.2]
    exact Finset.single_le_sum (fun j _ => hc.1 j) (Finset.mem_univ i)

lemma single_mem_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Pi.single i 1 : ι → ℝ) ∈ simplex ι := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma simplex_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] : (simplex ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_, single_mem_simplex i⟩

end Simplex

section Proj

variable {m n : Type*} [Fintype m] [Fintype n] {ι : Type*} [Fintype ι]

/-- `P` is the nearest point to `y` in the convex hull of the points `g i`, expressed by
membership in the hull and the variational inequality against every generator. -/
def IsProj (g : ι → Matrix m n ℝ) (y P : Matrix m n ℝ) : Prop :=
  (∃ c ∈ simplex ι, P = ∑ i, c i • g i) ∧ ∀ i, finner (y - P) (g i - P) ≤ 0

omit [Fintype m] [Fintype n] in
lemma sum_smul_sub_of_mem_simplex {c : ι → ℝ} (hc : c ∈ simplex ι) (g : ι → Matrix m n ℝ)
    (P : Matrix m n ℝ) : ∑ i, c i • g i - P = ∑ i, c i • (g i - P) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc.2, one_smul]

lemma finner_sum_smul_sub {c : ι → ℝ} (hc : c ∈ simplex ι) (g : ι → Matrix m n ℝ)
    (Y P : Matrix m n ℝ) :
    finner Y (∑ i, c i • g i - P) = ∑ i, c i * finner Y (g i - P) := by
  rw [sum_smul_sub_of_mem_simplex hc, finner_sum_right]
  simp only [finner_smul_right]

lemma IsProj.finner_le {g : ι → Matrix m n ℝ} {y P : Matrix m n ℝ} (hP : IsProj g y P)
    {c : ι → ℝ} (hc : c ∈ simplex ι) : finner (y - P) (∑ i, c i • g i - P) ≤ 0 := by
  rw [finner_sum_smul_sub hc]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc.1 i) (hP.2 i)

lemma IsProj.unique {g : ι → Matrix m n ℝ} {y P P' : Matrix m n ℝ} (hP : IsProj g y P)
    (hP' : IsProj g y P') : P = P' := by
  obtain ⟨c, hc, rfl⟩ := hP.1
  obtain ⟨c', hc', rfl⟩ := hP'.1
  have h1 := hP.finner_le hc'
  have h2 := hP'.finner_le hc
  have h3 : finner (∑ i, c' i • g i - ∑ i, c i • g i) (∑ i, c' i • g i - ∑ i, c i • g i) =
      finner (y - ∑ i, c i • g i) (∑ i, c' i • g i - ∑ i, c i • g i) +
        finner (y - ∑ i, c' i • g i) (∑ i, c i • g i - ∑ i, c' i • g i) := by
    have : ∑ i, c i • g i - ∑ i, c' i • g i = -(∑ i, c' i • g i - ∑ i, c i • g i) := by abel
    rw [this, finner_comm _ (-_), finner_neg_left, finner_comm _ (y - _), ← sub_eq_add_neg,
      ← finner_sub_left]
    congr 1
    abel
  have h4 := eq_zero_of_finner_self_le (h3.le.trans (by linarith))
  exact (sub_eq_zero.mp h4).symm

lemma nonneg_of_forall_small {a b : ℝ}
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ 2 * t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  set t := min 1 (-a / (|b| + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos (neg_pos.mpr ha) hb1)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (|b| + 1) ≤ -a := by
    have : t ≤ -a / (|b| + 1) := min_le_right _ _
    rwa [le_div_iff₀ hb1] at this
  have h0 := h t ⟨ht0, ht1⟩
  have hbb : t ^ 2 * b ≤ t ^ 2 * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg t)
  have h5 : t * (t * (|b| + 1)) ≤ t * (-a) := mul_le_mul_of_nonneg_left ht2 ht0.le
  have h6 : t * a < 0 := mul_neg_of_pos_of_neg ht0 ha
  nlinarith

lemma exists_isProj [Nonempty ι] (g : ι → Matrix m n ℝ) (y : Matrix m n ℝ) :
    ∃ P, IsProj g y P := by
  classical
  set φ : (ι → ℝ) → ℝ := fun c => finner (∑ i, c i • g i - y) (∑ i, c i • g i - y) with hφdef
  have hS : Continuous fun c : ι → ℝ => ∑ i, c i • g i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hφ : Continuous φ := continuous_finner (hS.sub continuous_const) (hS.sub continuous_const)
  obtain ⟨c, hc, hmin⟩ :=
    (isCompact_simplex ι).exists_isMinOn (simplex_nonempty ι) hφ.continuousOn
  refine ⟨∑ i, c i • g i, ⟨c, hc, rfl⟩, fun k => ?_⟩
  set P := ∑ i, c i • g i with hPdef
  have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ 2 * t * finner (P - y) (g k - P) + t ^ 2 * finner (g k - P) (g k - P) := by
    intro t ht
    set c' : ι → ℝ := (1 - t) • c + t • Pi.single k 1 with hc'def
    have hc' : c' ∈ simplex ι := by
      refine ⟨fun j => ?_, ?_⟩
      · have h1 : 0 ≤ (Pi.single k 1 : ι → ℝ) j := (single_mem_simplex k).1 j
        have h2 := hc.1 j
        have h3 : 0 ≤ 1 - t := by linarith [ht.2]
        simp only [hc'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg h3 h2) (mul_nonneg ht.1.le h1)
      · simp only [hc'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hc.2, (single_mem_simplex k).2]
        ring
    have hsum : ∑ i, c' i • g i = P + t • (g k - P) := by
      simp only [hc'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, Pi.single_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hPdef]
      module
    have hle : φ c ≤ φ c' := (isMinOn_iff.mp hmin) c' hc'
    simp only [hφdef, hsum, ← hPdef] at hle
    have : P + t • (g k - P) - y = (P - y) + t • (g k - P) := by abel
    rw [this, finner_add_smul_self] at hle
    linarith
  have h := nonneg_of_forall_small key
  have : y - P = -(P - y) := by abel
  rw [this, finner_neg_left]
  linarith

/-- The nearest point to `y` in the convex hull of the `g i`. -/
noncomputable def proj [Nonempty ι] (g : ι → Matrix m n ℝ) (y : Matrix m n ℝ) : Matrix m n ℝ :=
  Classical.choose (exists_isProj g y)

lemma proj_spec [Nonempty ι] (g : ι → Matrix m n ℝ) (y : Matrix m n ℝ) :
    IsProj g y (proj g y) :=
  Classical.choose_spec (exists_isProj g y)

lemma proj_eq_of_isProj [Nonempty ι] {g : ι → Matrix m n ℝ} {y P : Matrix m n ℝ}
    (h : IsProj g y P) : proj g y = P :=
  (proj_spec g y).unique h

/-- Pythagoras-type inequality for the nearest point. -/
lemma IsProj.add_le {g : ι → Matrix m n ℝ} {y P : Matrix m n ℝ} (hP : IsProj g y P)
    {c : ι → ℝ} (hc : c ∈ simplex ι) :
    finner (∑ i, c i • g i - P) (∑ i, c i • g i - P) + finner (P - y) (P - y) ≤
      finner (∑ i, c i • g i - y) (∑ i, c i • g i - y) := by
  have h1 := hP.finner_le hc
  have e : ∑ i, c i • g i - y = (∑ i, c i • g i - P) + (P - y) := by abel
  have e2 : P - y = -(y - P) := by abel
  rw [e, finner_add_self]
  have : finner (∑ i, c i • g i - P) (P - y) = -finner (y - P) (∑ i, c i • g i - P) := by
    rw [finner_comm, e2, finner_neg_left]
  rw [this]
  linarith

theorem continuous_proj {X : Type*} [TopologicalSpace X] [Nonempty ι]
    {g : X → ι → Matrix m n ℝ} {y : X → Matrix m n ℝ}
    (hg : ∀ i, Continuous fun x => g x i) (hy : Continuous y) :
    Continuous fun x => proj (g x) (y x) := by
  classical
  set Φ : X × (ι → ℝ) → ℝ := fun p =>
    finner (∑ i, p.2 i • g p.1 i - y p.1) (∑ i, p.2 i • g p.1 i - y p.1) with hΦdef
  have hS : Continuous fun p : X × (ι → ℝ) => ∑ i, p.2 i • g p.1 i :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((hg i).comp continuous_fst)
  have hΦ : Continuous Φ :=
    continuous_finner (hS.sub (hy.comp continuous_fst)) (hS.sub (hy.comp continuous_fst))
  set V : X → ℝ := fun x => sInf ((fun c => Φ (x, c)) '' simplex ι) with hVdef
  have hV : Continuous V := (isCompact_simplex ι).continuous_sInf (f := fun x c => Φ (x, c)) hΦ
  have hVeq : ∀ x, V x = finner (proj (g x) (y x) - y x) (proj (g x) (y x) - y x) := by
    intro x
    have hP := proj_spec (g x) (y x)
    obtain ⟨cP, hcP, hPe⟩ := hP.1
    apply le_antisymm
    · have hbdd : BddBelow ((fun c => Φ (x, c)) '' simplex ι) :=
        ⟨0, by rintro _ ⟨c, _, rfl⟩; exact finner_self_nonneg _⟩
      have := csInf_le hbdd (Set.mem_image_of_mem (fun c => Φ (x, c)) hcP)
      simpa only [hVdef, hΦdef, ← hPe] using this
    · refine le_csInf ((simplex_nonempty ι).image _) ?_
      rintro _ ⟨c, hc, rfl⟩
      have h1 := hP.add_le hc
      have h2 := finner_self_nonneg (∑ i, c i • g x i - proj (g x) (y x))
      simp only [hΦdef]
      linarith
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨c₀, hc₀, hP₀⟩ := (proj_spec (g x₀) (y x₀)).1
  set Q : X → Matrix m n ℝ := fun x => ∑ i, c₀ i • g x i with hQdef
  have hQ : Continuous Q := continuous_finsetSum _ fun i _ => (hg i).const_smul (c₀ i)
  set k : X → ℝ := fun x => Φ (x, c₀) - V x with hkdef
  have hk : Continuous k := (hΦ.comp (continuous_id.prodMk continuous_const)).sub hV
  have hk0 : k x₀ = 0 := by
    simp only [hkdef, hVeq, hΦdef, ← hP₀, sub_self]
  have hbound : ∀ x i j, (Q x - proj (g x) (y x)) i j ^ 2 ≤ k x := by
    intro x i j
    have h1 := (proj_spec (g x) (y x)).add_le hc₀
    have h2 := sq_le_finner_self (Q x - proj (g x) (y x)) i j
    simp only [hkdef, hVeq, hΦdef]
    simp only [hQdef] at h2
    linarith
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have hR : Tendsto (fun x => (Q x - proj (g x) (y x)) i j) (𝓝 x₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (?_ : Tendsto (fun x => Real.sqrt (k x)) (𝓝 x₀) (𝓝 0))
    · rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (hbound x i j)
    · have := (hk.tendsto x₀).sqrt
      rwa [hk0, Real.sqrt_zero] at this
  have hQt : Tendsto (fun x => Q x i j) (𝓝 x₀) (𝓝 (Q x₀ i j)) := (hQ.matrix_elem i j).tendsto x₀
  have := hQt.sub hR
  simp only [sub_zero, Matrix.sub_apply, sub_sub_cancel] at this
  have hQ0 : Q x₀ = proj (g x₀) (y x₀) := hP₀.symm
  rw [hQ0] at this
  exact this

end Proj

end SignLemmaAux
end PuseyRudolph
