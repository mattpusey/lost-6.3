/-
The abstract equivariant "door in, door out" double count.
-/
import PuseyRudolph.Topology.Parity

namespace PuseyRudolph

section aux
open scoped Pointwise

/-- If a finite group `G` acts freely on a finite set `S` (all stabilisers trivial), then `|G|`
divides the sum over `S` of any `G`-invariant function `f : α → ℕ` (`S` is a disjoint union of
orbits of size `|G|`). -/
theorem card_dvd_sum_of_free {G α : Type*} [Group G] [Fintype G] [MulAction G α]
    [DecidableEq α] (f : α → ℕ) (S : Finset α) (hS : ∀ g : G, ∀ a ∈ S, g • a ∈ S)
    (hfree : ∀ g : G, ∀ a ∈ S, g • a = a → g = 1)
    (hf : ∀ g : G, ∀ a ∈ S, f (g • a) = f a) :
    Fintype.card G ∣ ∑ a ∈ S, f a := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    have hinj : Function.Injective (fun g : G => g • a) := by
      intro g h hgh
      have h1 : (h⁻¹ * g) • a = a := by
        rw [mul_smul]
        have hgh' : g • a = h • a := hgh
        rw [hgh', inv_smul_smul]
      exact (inv_mul_eq_one.mp (hfree _ a ha h1)).symm
    set O : Finset α := Finset.univ.image (fun g : G => g • a) with hO
    have hmemO : ∀ b, b ∈ O ↔ ∃ g : G, g • a = b := by
      intro b; simp [hO]
    have hOS : O ⊆ S := by
      intro b hb
      obtain ⟨g, rfl⟩ := (hmemO b).mp hb
      exact hS g a ha
    have hsumO : ∑ b ∈ O, f b = Fintype.card G * f a := by
      rw [hO, Finset.sum_image (fun x _ y _ h => hinj h)]
      simp [hf _ a ha]
    have hSO : S \ O ⊂ S := Finset.sdiff_ssubset hOS ⟨a, (hmemO a).mpr ⟨1, one_smul G a⟩⟩
    have hrest : Fintype.card G ∣ ∑ b ∈ S \ O, f b := by
      apply ih _ hSO
      · intro g b hb
        rw [Finset.mem_sdiff] at hb ⊢
        refine ⟨hS g b hb.1, fun hgb => hb.2 ?_⟩
        obtain ⟨h, hh⟩ := (hmemO _).mp hgb
        exact (hmemO b).mpr ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
      · intro g b hb; exact hfree g b (Finset.sdiff_subset hb)
      · intro g b hb; exact hf g b (Finset.sdiff_subset hb)
    rw [← Finset.sum_sdiff hOS, hsumO]
    exact dvd_add hrest (dvd_mul_right _ _)

/-- A `G`-equivariant-up-to-inclusion family of finsets has `G`-invariant cardinality. -/
theorem card_smul_eq_of_smul_subset {G α β : Type*} [Group G] [MulAction G α] [MulAction G β]
    [DecidableEq β] (F : α → Finset β) (h : ∀ (g : G) (a : α), g • F a ⊆ F (g • a))
    (g : G) (a : α) : (F (g • a)).card = (F a).card := by
  apply le_antisymm
  · have := Finset.card_le_card (h g⁻¹ (g • a))
    rwa [inv_smul_smul, Finset.card_smul_finset] at this
  · have := Finset.card_le_card (h g a)
    rwa [Finset.card_smul_finset] at this

end aux

open scoped Classical in
/-- Each cell of `n + 2` points in general position has an even number of zero facets. -/
theorem even_card_zero_facets_of_cell {X V : Type*} [DecidableEq X] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (n : ℕ) (hn : Module.finrank ℝ V = n) (y : X → V)
    (c : Finset X) (hc : c.card = n + 2)
    (hgen : ∀ S : Finset X, S ⊆ c → S.card ≤ n →
      (0 : V) ∉ convexHull ℝ (y '' (S : Set X))) :
    Even ((c.powersetCard (n + 1)).filter
      (fun τ : Finset X => (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)))).card := by
  have hι : Fintype.card c = Module.finrank ℝ V + 2 := by rw [Fintype.card_coe, hc, hn]
  have key := even_ncard_zero_facets hι (fun i : c => y i.1) (by
    intro S hS
    have hsub : S.map (Function.Embedding.subtype _) ⊆ c := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact i.2
    have := hgen _ hsub (by rw [Finset.card_map]; omega)
    convert this using 3
    ext v; simp)
  have hset : ∀ j : c, (fun i : c => y i.1) '' {i | i ≠ j} =
      y '' ((c.erase j.1 : Finset X) : Set X) := by
    intro j; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact ⟨i.1, ⟨i.2, fun h => hij (Subtype.ext h)⟩, rfl⟩
    · rintro ⟨x, ⟨hxc, hxj⟩, rfl⟩
      exact ⟨⟨x, hxc⟩, fun h => hxj (congrArg Subtype.val h), rfl⟩
  set F := (c.powersetCard (n + 1)).filter
    (fun τ : Finset X => (0 : V) ∈ convexHull ℝ (y '' (τ : Set X))) with hF
  have hcongr : {j : c | (0 : V) ∈ convexHull ℝ ((fun i : c => y i.1) '' {i | i ≠ j})}.ncard =
      (F : Set (Finset X)).ncard := by
    apply Set.ncard_congr (fun j _ => c.erase j.1)
    · intro j hj
      rw [Set.mem_ofPred_eq] at hj
      rw [Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.erase_subset _ _, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem j.2, hc]; rfl
      · rw [← hset]; exact hj
    · intro a b _ _ h; exact Subtype.ext ((Finset.erase_inj c a.2).mp h)
    · intro τ hτ
      rw [Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_powersetCard] at hτ
      obtain ⟨⟨hτc, hτcard⟩, hτP⟩ := hτ
      have hss : τ ⊂ c :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hτc, fun h => by rw [h] at hτcard; omega⟩
      obtain ⟨j, hjc, hjτ⟩ := Finset.exists_of_ssubset hss
      have heq : c.erase j = τ := by
        symm; apply Finset.eq_of_subset_of_card_le
        · exact Finset.subset_erase.mpr ⟨hτc, hjτ⟩
        · rw [Finset.card_erase_of_mem hjc]; omega
      refine ⟨⟨j, hjc⟩, ?_, heq⟩
      rw [Set.mem_ofPred_eq, hset]
      rw [heq]; exact hτP
  rw [Set.ncard_coe_finset] at hcongr
  rw [← hcongr]; exact key

open scoped Classical in
/-- **Equivariant parity count.**  Let `𝒞` be a finite family of "cells", each a set of
`n + 2` points of `X`, such that every set of `n + 1` points lies in at most two cells
(a pseudo-manifold with boundary).  Let a finite group `G` act on `X` preserving `𝒞`, and let
`y : X → V` be an equivariant labelling by vectors of an `n`-dimensional representation `ρ`,
in general position on every cell (the origin is not in the convex hull of the labels of any
`≤ n` points of a cell).  Call a set `τ` of `n + 1` points a *zero facet* if the origin lies
in the convex hull of its labels.  Suppose `G` acts freely on the points of every cell having
a zero facet (`g • x ∈ c` with `x ∈ c` forces `g = 1`).
Then the number of *boundary* zero facets (zero facets lying in exactly one cell) is divisible
by `2 * |G|`. -/
theorem two_mul_card_dvd_card_boundary_zero_facets
    {X : Type*} [DecidableEq X]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {G : Type*} [Group G] [Fintype G] [MulAction G X]
    (ρ : Representation ℝ G V) (n : ℕ) (hn : Module.finrank ℝ V = n)
    (𝒞 : Finset (Finset X)) (y : X → V)
    (hcard : ∀ c ∈ 𝒞, c.card = n + 2)
    (hinv : ∀ (g : G), ∀ c ∈ 𝒞, c.image (fun x => g • x) ∈ 𝒞)
    (hy : ∀ (g : G) (x : X), y (g • x) = ρ g (y x))
    (hpair : ∀ τ : Finset X, τ.card = n + 1 → (𝒞.filter (fun c => τ ⊆ c)).card ≤ 2)
    (hgen : ∀ c ∈ 𝒞, ∀ S : Finset X, S ⊆ c → S.card ≤ n →
      (0 : V) ∉ convexHull ℝ (y '' (S : Set X)))
    (hfree : ∀ c ∈ 𝒞, (∃ τ : Finset X, τ ⊆ c ∧ τ.card = n + 1 ∧
        (0 : V) ∈ convexHull ℝ (y '' (τ : Set X))) →
      ∀ (g : G), ∀ x ∈ c, g • x ∈ c → g = 1) :
    2 * Fintype.card G ∣
      ((𝒞.biUnion (fun c => c.powersetCard (n + 1))).filter (fun τ =>
        (𝒞.filter (fun c => τ ⊆ c)).card = 1 ∧
          (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)))).card := by
  open scoped Pointwise in
    have hinv' : ∀ (g : G), ∀ c ∈ 𝒞, g • c ∈ 𝒞 := hinv
    -- the zero-facet predicate is invariant
    have hP : ∀ (g : G) (τ : Finset X), (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)) →
        (0 : V) ∈ convexHull ℝ (y '' ((g • τ : Finset X) : Set X)) := by
      intro g τ h
      have hset : y '' ((g • τ : Finset X) : Set X) = (ρ g) '' (y '' (τ : Set X)) := by
        ext v
        simp only [Finset.coe_smul_finset, Set.mem_image, Set.mem_smul_set, Finset.mem_coe]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨y x, ⟨x, hx, rfl⟩, (hy g x).symm⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨g • x, ⟨x, hx, rfl⟩, hy g x⟩
      rw [hset, ← LinearMap.image_convexHull]
      exact ⟨0, h, map_zero _⟩
    -- abstractions
    obtain ⟨m, hm⟩ : ∃ m : Finset X → ℕ, ∀ τ, m τ = (𝒞.filter (fun c => τ ⊆ c)).card :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Finset X → ℕ, ∀ c, z c = ((c.powersetCard (n + 1)).filter
        (fun τ : Finset X => (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)))).card := ⟨_, fun _ => rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Finset X), ∀ τ, τ ∈ Z ↔ (∃ c ∈ 𝒞, τ ⊆ c) ∧ τ.card = n + 1 ∧
        (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)) :=
      ⟨(𝒞.biUnion (fun c => c.powersetCard (n + 1))).filter
        (fun τ : Finset X => (0 : V) ∈ convexHull ℝ (y '' (τ : Set X))), fun τ => by
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨c, hc, hτc, hτ⟩, h⟩; exact ⟨⟨c, hc, hτc⟩, hτ, h⟩
          · rintro ⟨⟨c, hc, hτc⟩, hτ, h⟩; exact ⟨⟨c, hc, hτc, hτ⟩, h⟩⟩
    -- invariance of `m` and `z`
    have hm_smul : ∀ (g : G) (τ : Finset X), m (g • τ) = m τ := by
      intro g τ
      rw [hm, hm]
      refine card_smul_eq_of_smul_subset (fun τ : Finset X => 𝒞.filter (fun c => τ ⊆ c)) ?_ g τ
      intro g τ c hc
      obtain ⟨c', hc', rfl⟩ := Finset.mem_smul_finset.mp hc
      rw [Finset.mem_filter] at hc' ⊢
      exact ⟨hinv' g c' hc'.1, Finset.smul_finset_subset_smul_finset hc'.2⟩
    have hz_smul : ∀ (g : G) (c : Finset X), z (g • c) = z c := by
      intro g c
      rw [hz, hz]
      refine card_smul_eq_of_smul_subset (fun c : Finset X => (c.powersetCard (n + 1)).filter
        (fun τ : Finset X => (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)))) ?_ g c
      intro g c τ hτ
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_smul_finset.mp hτ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hτ' ⊢
      exact ⟨⟨Finset.smul_finset_subset_smul_finset hτ'.1.1, by
        rw [Finset.card_smul_finset, hτ'.1.2]⟩, hP g τ' hτ'.2⟩
    -- each `z c` is even
    have hz_even : ∀ c ∈ 𝒞, Even (z c) := by
      intro c hc
      rw [hz]
      exact even_card_zero_facets_of_cell n hn y c (hcard c hc) (hgen c hc)
    -- double counting
    have hdc : ∑ c ∈ 𝒞, z c = ∑ τ ∈ Z, m τ := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := 𝒞) (t := Z)
        (r := fun c τ => τ ⊆ c)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      convert this using 1
      · apply Finset.sum_congr rfl
        intro c hc
        rw [hz]
        congr 1
        ext τ
        simp only [Finset.mem_filter, Finset.mem_powersetCard, hZ]
        constructor
        · rintro ⟨⟨hτc, hτ⟩, h⟩; exact ⟨⟨⟨c, hc, hτc⟩, hτ, h⟩, hτc⟩
        · rintro ⟨⟨-, hτ, h⟩, hτc⟩; exact ⟨⟨hτc, hτ⟩, h⟩
      · apply Finset.sum_congr rfl
        intro τ _
        rw [hm]
    -- `m τ ∈ {1, 2}` on `Z`
    have hm_pos : ∀ τ ∈ Z, 1 ≤ m τ := by
      intro τ hτ
      obtain ⟨⟨c, hc, hτc⟩, -, -⟩ := (hZ τ).mp hτ
      rw [hm, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨c, Finset.mem_filter.mpr ⟨hc, hτc⟩⟩
    have hm_le : ∀ τ ∈ Z, m τ ≤ 2 := by
      intro τ hτ
      rw [hm]; exact hpair τ ((hZ τ).mp hτ).2.1
    -- split
    have hsplit : ∑ τ ∈ Z, m τ = (Z.filter (fun τ => m τ = 1)).card +
        2 * (Z.filter (fun τ => ¬ m τ = 1)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Z (fun τ => m τ = 1), Finset.card_eq_sum_ones,
        Finset.card_eq_sum_ones, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro τ hτ; exact (Finset.mem_filter.mp hτ).2
      · apply Finset.sum_congr rfl; intro τ hτ
        rw [Finset.mem_filter] at hτ
        have := hm_pos τ hτ.1; have := hm_le τ hτ.1; omega
    -- `|G|` divides the number of interior zero facets
    have hZ2 : Fintype.card G ∣ (Z.filter (fun τ => ¬ m τ = 1)).card := by
      rw [Finset.card_eq_sum_ones]
      apply card_dvd_sum_of_free (fun _ => 1)
      · intro g τ hτ
        rw [Finset.mem_filter, hZ] at hτ ⊢
        obtain ⟨⟨⟨c, hc, hτc⟩, hτcard, hτP⟩, hτm⟩ := hτ
        exact ⟨⟨⟨g • c, hinv' g c hc, Finset.smul_finset_subset_smul_finset hτc⟩,
          by rw [Finset.card_smul_finset, hτcard], hP g τ hτP⟩, by rw [hm_smul]; exact hτm⟩
      · intro g τ hτ hgτ
        rw [Finset.mem_filter, hZ] at hτ
        obtain ⟨⟨⟨c, hc, hτc⟩, hτcard, hτP⟩, -⟩ := hτ
        obtain ⟨x, hx⟩ : τ.Nonempty := by rw [← Finset.card_pos, hτcard]; omega
        have hgx : g • x ∈ τ := by rw [← hgτ]; exact Finset.smul_mem_smul_finset hx
        exact hfree c hc ⟨τ, hτc, hτcard, hτP⟩ g x (hτc hx) (hτc hgx)
      · intro _ _ _; rfl
    -- `2 * |G|` divides the total incidence count
    have hcells : 2 * Fintype.card G ∣ ∑ c ∈ 𝒞, z c := by
      rw [← Finset.sum_filter_ne_zero]
      have h2 : ∑ c ∈ 𝒞.filter (fun c => z c ≠ 0), z c =
          2 * ∑ c ∈ 𝒞.filter (fun c => z c ≠ 0), z c / 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        exact (Nat.two_mul_div_two_of_even (hz_even c (Finset.mem_filter.mp hc).1)).symm
      rw [h2]
      apply mul_dvd_mul_left 2
      apply card_dvd_sum_of_free (fun c => z c / 2)
      · intro g c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨hinv' g c hc.1, by rw [hz_smul]; exact hc.2⟩
      · intro g c hc hgc
        rw [Finset.mem_filter] at hc
        obtain ⟨hc, hzc⟩ := hc
        have hne : ((c.powersetCard (n + 1)).filter
            (fun τ : Finset X => (0 : V) ∈ convexHull ℝ (y '' (τ : Set X)))).Nonempty := by
          rw [← Finset.card_pos, ← hz]; omega
        obtain ⟨τ, hτ⟩ := hne
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hτ
        obtain ⟨x, hx⟩ : c.Nonempty := by rw [← Finset.card_pos, hcard c hc]; omega
        have hgx : g • x ∈ c := by rw [← hgc]; exact Finset.smul_mem_smul_finset hx
        exact hfree c hc ⟨τ, hτ.1.1, hτ.1.2, hτ.2⟩ g x hx hgx
      · intro g c _
        simp only [hz_smul]
    -- conclude
    have hmain : 2 * Fintype.card G ∣ (Z.filter (fun τ => m τ = 1)).card := by
      rw [hdc, hsplit] at hcells
      exact (Nat.dvd_add_left (mul_dvd_mul_left 2 hZ2)).mp hcells
    convert hmain using 2
    ext τ
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, hZ, hm]
    constructor
    · rintro ⟨⟨c, hc, hτc, hτ⟩, h1, h⟩; exact ⟨⟨⟨c, hc, hτc⟩, hτ, h⟩, h1⟩
    · rintro ⟨⟨⟨c, hc, hτc⟩, hτ, h⟩, h1⟩; exact ⟨⟨c, hc, hτc, hτ⟩, h1, h⟩

end PuseyRudolph

#print axioms PuseyRudolph.two_mul_card_dvd_card_boundary_zero_facets
