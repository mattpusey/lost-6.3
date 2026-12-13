/-
Generic equivariant perturbations and stability of "the origin is in the hull".
-/
import Mathlib

namespace PuseyRudolph

open Filter Topology MeasureTheory in
/-- A point `a` can be moved by an arbitrarily small vector off finitely many proper
subspaces. -/
theorem frequently_nhds_zero_add_notMem_submodule
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {I : Type*} [Finite I] (W : I → Submodule ℝ V) (hW : ∀ i, W i ≠ ⊤) (a : V) :
    ∃ᶠ v in 𝓝 (0 : V), ∀ i, a + v ∉ W i := by
  borelize V
  rw [Filter.frequently_iff]
  intro U hU
  by_contra hcon
  push Not at hcon
  have hsub : U ⊆ ⋃ i, (fun v => a + v) ⁻¹' (W i : Set V) := by
    intro v hv
    obtain ⟨i, hi⟩ := hcon v hv
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have h0 : (Measure.addHaar : Measure V) (⋃ i, (fun v => a + v) ⁻¹' (W i : Set V)) = 0 := by
    refine measure_iUnion_null fun i => ?_
    rw [measure_preimage_add]
    exact Measure.addHaar_submodule _ _ (hW i)
  have hpos := Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure V) hU
  exact hpos.ne' (measure_mono_null hsub h0)

open Filter Topology in
/-- Finset-indexed version. -/
theorem frequently_nhds_zero_add_notMem_submodule_finset
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} (I : Finset ι) (W : ι → Submodule ℝ V) (hW : ∀ i ∈ I, W i ≠ ⊤) (a : V) :
    ∃ᶠ v in 𝓝 (0 : V), ∀ i ∈ I, a + v ∉ W i :=
  (frequently_nhds_zero_add_notMem_submodule (fun i : I => W i) (fun i => hW i i.2) a).mono
    fun _ hv i hi => hv ⟨i, hi⟩

open Filter Topology in
/-- All sufficiently small vectors have small images under finitely many linear maps. -/
theorem eventually_nhds_zero_norm_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : Type*} [Finite G] (T : G → V →ₗ[ℝ] V) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ g, ‖T g v‖ ≤ ε := by
  rw [Filter.eventually_all]
  intro g
  have hc : Continuous (T g) := LinearMap.continuous_of_finiteDimensional (T g)
  have : Tendsto (T g) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  exact this.eventually (Metric.closedBall_mem_nhds 0 hε) |>.mono fun v hv => by
    simpa using hv

/-- **Generic equivariant perturbation.**  Let a finite group `G` act on `X`, freely on the
`G`-invariant finite set `Act` of "active" points, let `ρ` be a representation of `G` on the
finite-dimensional normed space `V`, and let `y : X → V` be equivariant.  Let `𝒮` be a finite
family of subsets of `Act`, each with at most `finrank V` points lying in pairwise distinct
`G`-orbits.  Then for every `ε > 0` there is an equivariant perturbation `η : X → V`,
vanishing outside `Act` and of size at most `ε`, such that the perturbed labels `y + η` are
linearly independent on every `S ∈ 𝒮`. -/
theorem exists_equivariant_perturbation
    {X : Type*} [DecidableEq X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : Type*} [Group G] [Fintype G] [MulAction G X]
    (ρ : Representation ℝ G V) (y : X → V)
    (hy : ∀ (g : G) (x : X), y (g • x) = ρ g (y x))
    (Act : Finset X) (hAct : ∀ (g : G), ∀ x ∈ Act, g • x ∈ Act)
    (hfree : ∀ (g : G), ∀ x ∈ Act, g • x = x → g = 1)
    (𝒮 : Finset (Finset X)) (hsub : ∀ S ∈ 𝒮, S ⊆ Act)
    (hcard : ∀ S ∈ 𝒮, S.card ≤ Module.finrank ℝ V)
    (horb : ∀ S ∈ 𝒮, ∀ x ∈ S, ∀ x' ∈ S, ∀ g : G, g • x = x' → x = x')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : X → V, (∀ (g : G) (x : X), η (g • x) = ρ g (η x)) ∧ (∀ x, ‖η x‖ ≤ ε) ∧
      (∀ x, x ∉ Act → η x = 0) ∧
      ∀ S ∈ 𝒮, LinearIndependent ℝ (fun x : (S : Set X) => y x + η x) := by
  classical
  -- Induction over a `G`-invariant set `P ⊆ Act` of processed points.
  have key : ∀ P : Finset X, (∀ (g : G), ∀ x ∈ P, g • x ∈ P) → P ⊆ Act →
      ∃ η : X → V, (∀ (g : G) (x : X), η (g • x) = ρ g (η x)) ∧ (∀ x, ‖η x‖ ≤ ε) ∧
        (∀ x, x ∉ P → η x = 0) ∧
        ∀ S ∈ 𝒮, LinearIndepOn ℝ (fun x => y x + η x) ((S ∩ P : Finset X) : Set X) := by
    intro P
    induction P using Finset.strongInduction with
    | H P ih =>
    intro hPinv hPAct
    rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀P⟩
    · refine ⟨0, fun g x => by simp, fun x => by simp [hε.le], fun x _ => rfl, fun S _ => ?_⟩
      rw [Finset.inter_empty, Finset.coe_empty]
      exact linearIndepOn_empty ℝ _
    have hx₀Act : x₀ ∈ Act := hPAct hx₀P
    -- uniqueness of the group element reaching a point of the orbit of `x₀`
    have huniq : ∀ g h : G, g • x₀ = h • x₀ → g = h := by
      intro g h hgh
      have h1 : (h⁻¹ * g) • x₀ = x₀ := by rw [mul_smul, hgh, inv_smul_smul]
      exact (inv_mul_eq_one.mp (hfree _ x₀ hx₀Act h1)).symm
    -- the points of `P` outside the orbit of `x₀`
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset X, ∀ x, x ∈ Q ↔ x ∈ P ∧ ¬ ∃ g : G, g • x₀ = x :=
      ⟨P.filter (fun x => ¬ ∃ g : G, g • x₀ = x), fun x => by simp⟩
    have hQsubP : Q ⊆ P := fun x hx => ((hQ x).mp hx).1
    have hQP : Q ⊂ P := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hQsubP, fun h => ?_⟩
      have h1 : x₀ ∈ Q := h ▸ hx₀P
      exact ((hQ x₀).mp h1).2 ⟨1, one_smul _ _⟩
    have hnotO_smul : ∀ (g : G) x, (¬ ∃ k : G, k • x₀ = x) → ¬ ∃ k : G, k • x₀ = g • x := by
      rintro g x hx ⟨k, hk⟩
      exact hx ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
    have hQinv : ∀ (g : G), ∀ x ∈ Q, g • x ∈ Q := by
      intro g x hx
      rw [hQ] at hx ⊢
      exact ⟨hPinv g x hx.1, hnotO_smul g x hx.2⟩
    have hQAct : Q ⊆ Act := hQsubP.trans hPAct
    obtain ⟨η, hηeq, hηnorm, hηzero, hηli⟩ := ih Q hQP hQinv hQAct
    -- the subspaces to avoid
    obtain ⟨Wsp, hWsp⟩ : ∃ W : Finset X → Submodule ℝ V, ∀ S,
        W S = Submodule.span ℝ ((fun x => y x + η x) '' ((S ∩ Q : Finset X) : Set X)) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨I, hI⟩ : ∃ I : Finset (Finset X × G), ∀ p, p ∈ I ↔ p.1 ∈ 𝒮 ∧ p.2 • x₀ ∈ p.1 :=
      ⟨(𝒮 ×ˢ Finset.univ).filter (fun p => p.2 • x₀ ∈ p.1), fun p => by simp⟩
    have hWne : ∀ p ∈ I, (Wsp p.1).comap (ρ p.2) ≠ ⊤ := by
      intro p hp
      obtain ⟨hS, hp2⟩ := (hI p).mp hp
      have hcardlt : (p.1 ∩ Q).card < p.1.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h => ?_⟩
        have h1 : p.2 • x₀ ∈ p.1 ∩ Q := by rw [h]; exact hp2
        rw [Finset.mem_inter, hQ] at h1
        exact h1.2.2 ⟨p.2, rfl⟩
      have hfin : Module.finrank ℝ (Wsp p.1) < Module.finrank ℝ V := by
        calc Module.finrank ℝ (Wsp p.1)
            ≤ ((p.1 ∩ Q).image (fun x => y x + η x)).card := by
              have := finrank_span_finset_le_card (R := ℝ)
                ((p.1 ∩ Q).image (fun x => y x + η x))
              rw [hWsp, ← Finset.coe_image]
              exact this
          _ ≤ (p.1 ∩ Q).card := Finset.card_image_le
          _ < p.1.card := hcardlt
          _ ≤ Module.finrank ℝ V := hcard _ hS
      intro htop
      apply hfin.ne
      have hW : Wsp p.1 = ⊤ := by
        rw [eq_top_iff]
        intro w _
        have h' : ρ p.2⁻¹ w ∈ (Wsp p.1).comap (ρ p.2) := by
          rw [htop]; exact Submodule.mem_top
        rw [Submodule.mem_comap, Representation.self_inv_apply] at h'
        exact h'
      rw [hW, finrank_top]
    -- choose the new vector `v`
    obtain ⟨v, hvavoid, hvnorm⟩ := ((frequently_nhds_zero_add_notMem_submodule_finset I
        (fun p => (Wsp p.1).comap (ρ p.2)) hWne (y x₀)).and_eventually
        (eventually_nhds_zero_norm_le (fun g => ρ g) ε hε)).exists
    -- extend `η` to the orbit of `x₀`
    obtain ⟨η', hη'O, hη'n⟩ : ∃ η' : X → V, (∀ g : G, η' (g • x₀) = ρ g v) ∧
        (∀ x, (¬ ∃ g : G, g • x₀ = x) → η' x = η x) := by
      refine ⟨fun x => if h : ∃ g : G, g • x₀ = x then ρ h.choose v else η x, ?_, ?_⟩
      · intro g
        have h : ∃ k : G, k • x₀ = g • x₀ := ⟨g, rfl⟩
        simp only [dite_eq_left h]
        rw [huniq _ _ h.choose_spec]
      · intro x hx
        simp only [dite_eq_right hx]
    refine ⟨η', ?_, ?_, ?_, ?_⟩
    · -- equivariance
      intro g x
      by_cases hx : ∃ k : G, k • x₀ = x
      · obtain ⟨k, rfl⟩ := hx
        rw [← mul_smul, hη'O, hη'O, map_mul, mul_apply_eq_comp]
      · rw [hη'n _ hx, hη'n _ (hnotO_smul g x hx), hηeq]
    · -- smallness
      intro x
      by_cases hx : ∃ k : G, k • x₀ = x
      · obtain ⟨k, rfl⟩ := hx
        rw [hη'O]; exact hvnorm k
      · rw [hη'n _ hx]; exact hηnorm x
    · -- vanishing outside `P`
      intro x hxP
      have hx : ¬ ∃ k : G, k • x₀ = x := by
        rintro ⟨k, rfl⟩; exact hxP (hPinv k x₀ hx₀P)
      rw [hη'n _ hx]
      exact hηzero x (fun hxQ => hxP (hQsubP hxQ))
    · -- linear independence
      intro S hS
      have hEq : Set.EqOn (fun x => y x + η x) (fun x => y x + η' x)
          ((S ∩ Q : Finset X) : Set X) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_inter, hQ] at hx
        simp only [hη'n _ hx.2.2]
      have hliQ := (hηli S hS).congr hEq
      by_cases hSO : ∃ g : G, g • x₀ ∈ S
      · obtain ⟨g, hg⟩ := hSO
        have hset : ((S ∩ P : Finset X) : Set X) =
            insert (g • x₀) ((S ∩ Q : Finset X) : Set X) := by
          ext x
          simp only [Finset.coe_inter, Set.mem_insert_iff, Set.mem_inter_iff, Finset.mem_coe]
          constructor
          · rintro ⟨hxS, hxP⟩
            by_cases hxO : ∃ k : G, k • x₀ = x
            · obtain ⟨k, rfl⟩ := hxO
              left
              exact (horb S hS (g • x₀) hg (k • x₀) hxS (k * g⁻¹)
                (by rw [mul_smul, inv_smul_smul])).symm
            · right
              exact ⟨hxS, (hQ x).mpr ⟨hxP, hxO⟩⟩
          · rintro (rfl | ⟨hxS, hxQ⟩)
            · exact ⟨hg, hPinv g x₀ hx₀P⟩
            · exact ⟨hxS, hQsubP hxQ⟩
        have hnotin : g • x₀ ∉ ((S ∩ Q : Finset X) : Set X) := by
          intro h
          rw [Finset.mem_coe, Finset.mem_inter, hQ] at h
          exact h.2.2 ⟨g, rfl⟩
        rw [hset, linearIndepOn_insert hnotin]
        refine ⟨hliQ, ?_⟩
        rw [← Set.image_congr hEq]
        have hp : (S, g) ∈ I := (hI (S, g)).mpr ⟨hS, hg⟩
        have h1 := hvavoid (S, g) hp
        simp only [Submodule.mem_comap, hWsp] at h1
        show y (g • x₀) + η' (g • x₀) ∉ _
        rw [hη'O, hy, ← map_add]
        exact h1
      · push Not at hSO
        have hset : ((S ∩ P : Finset X) : Set X) = ((S ∩ Q : Finset X) : Set X) := by
          ext x
          simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe]
          constructor
          · rintro ⟨hxS, hxP⟩
            refine ⟨hxS, (hQ x).mpr ⟨hxP, ?_⟩⟩
            rintro ⟨k, rfl⟩
            exact hSO k hxS
          · rintro ⟨hxS, hxQ⟩
            exact ⟨hxS, hQsubP hxQ⟩
        rw [hset]
        exact hliQ
  obtain ⟨η, h1, h2, h3, h4⟩ := key Act hAct (Finset.Subset.refl _)
  refine ⟨η, h1, h2, h3, fun S hS => ?_⟩
  have h5 := h4 S hS
  rw [Finset.inter_eq_left.mpr (hsub S hS)] at h5
  exact h5

/-- Linearly independent vectors do not have the origin in their convex hull. -/
theorem zero_notMem_convexHull_of_linearIndependent
    {V : Type*} [AddCommGroup V] [Module ℝ V] {X : Type*} (y : X → V) (S : Set X)
    (h : LinearIndependent ℝ (fun x : S => y x)) :
    (0 : V) ∉ convexHull ℝ (y '' S) := by
  intro h0
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span h).constr ℝ (fun _ => (1 : ℝ)))
  have hsub : y '' S ⊆ φ ⁻¹' {1} := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := LinearMap.congr_fun hφ (Module.Basis.span h ⟨x, hx⟩)
    rw [Module.Basis.constr_basis] at h1
    simpa [Module.Basis.coe_span_apply] using h1
  have := convexHull_min hsub (Convex.linear_preimage (𝕜 := ℝ) (convex_singleton (1 : ℝ)) φ) h0
  simp at this

/-- **Stability.**  If the origin lies in the interior of the convex hull of finitely many
vectors, it still lies in the convex hull after a sufficiently small perturbation of the
vectors. -/
theorem exists_pos_forall_zero_mem_convexHull
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι] (y : ι → V)
    (h : (0 : V) ∈ interior (convexHull ℝ (Set.range y))) :
    ∃ ε > 0, ∀ y' : ι → V, (∀ i, ‖y' i - y i‖ < ε) →
      (0 : V) ∈ convexHull ℝ (Set.range y') := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨r / 2, by positivity, fun y' hy' => ?_⟩
  by_contra h0
  have hcl : IsClosed (convexHull ℝ (Set.range y')) :=
    (Set.finite_range y').isClosed_convexHull ℝ
  obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl h0
  rw [map_zero] at hf0
  have hlow : ∀ i, -(‖f‖ * (r / 2)) < f (y i) := by
    intro i
    have h1 : u < f (y' i) := hfu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h2 := f.le_opNorm (y' i - y i)
    rw [map_sub, Real.norm_eq_abs] at h2
    have h3 : ‖f‖ * ‖y' i - y i‖ ≤ ‖f‖ * (r / 2) :=
      mul_le_mul_of_nonneg_left (hy' i).le (norm_nonneg _)
    have := le_abs_self (f (y' i) - f (y i))
    linarith
  have hsub : Set.range y ⊆ {v | -(‖f‖ * (r / 2)) < f v} := by
    rintro _ ⟨i, rfl⟩; exact hlow i
  have hhull := convexHull_min hsub (convex_halfSpace_gt (f : V →ₗ[ℝ] ℝ).isLinear _)
  have key : ∀ w : V, ‖w‖ < r → -(‖f‖ * (r / 2)) < f w := fun w hw =>
    hhull (hball (mem_ball_zero_iff.mpr hw))
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp [Set.range_eq_empty] at h
  have hfpos : 0 < ‖f‖ := by
    obtain ⟨i⟩ := hne
    have h1 : u < f (y' i) := hfu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [norm_pos_iff]
    rintro rfl
    simp at h1
    linarith
  obtain ⟨x, hx1, hx2⟩ := f.exists_lt_apply_of_lt_opNorm (show ‖f‖ / 2 < ‖f‖ by linarith)
  rw [Real.norm_eq_abs] at hx2
  have hrx : ‖r • x‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg x]
  rcases le_or_gt 0 (f x) with hfx | hfx
  · have := key (-(r • x)) (by rwa [norm_neg])
    rw [map_neg, map_smul, smul_eq_mul, abs_of_nonneg hfx] at *
    nlinarith
  · have := key (r • x) hrx
    rw [map_smul, smul_eq_mul, abs_of_neg hfx] at *
    nlinarith

/-- If the origin is not in the convex hull of finitely many vectors, this persists under
sufficiently small perturbations. -/
theorem exists_pos_forall_zero_notMem_convexHull
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι] (y : ι → V)
    (h : (0 : V) ∉ convexHull ℝ (Set.range y)) :
    ∃ ε > 0, ∀ y' : ι → V, (∀ i, ‖y' i - y i‖ < ε) →
      (0 : V) ∉ convexHull ℝ (Set.range y') := by
  have hcl : IsClosed (convexHull ℝ (Set.range y)) :=
    (Set.finite_range y).isClosed_convexHull ℝ
  obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl h
  rw [map_zero] at hf0
  refine ⟨u / (‖f‖ + 1), by positivity, fun y' hy' => ?_⟩
  have hpos : ∀ i, 0 < f (y' i) := by
    intro i
    have h1 : u < f (y i) := hfu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h2 := f.le_opNorm (y' i - y i)
    rw [map_sub, Real.norm_eq_abs] at h2
    have h3 : ‖f‖ * ‖y' i - y i‖ ≤ ‖f‖ * (u / (‖f‖ + 1)) :=
      mul_le_mul_of_nonneg_left (hy' i).le (norm_nonneg _)
    have h4 : ‖f‖ * (u / (‖f‖ + 1)) < u := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg f]
    have := neg_abs_le (f (y' i) - f (y i))
    linarith
  intro h0
  have hsub : Set.range y' ⊆ {v | 0 < f v} := by
    rintro _ ⟨i, rfl⟩; exact hpos i
  have := convexHull_min hsub (convex_halfSpace_gt (f : V →ₗ[ℝ] ℝ).isLinear 0) h0
  simp at this

end PuseyRudolph
