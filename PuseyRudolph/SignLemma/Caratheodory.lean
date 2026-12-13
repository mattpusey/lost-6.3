/-
Auxiliary material for page 2 of the paper ("Choosing the basis and the signs together"):
Carathéodory's theorem for convex combinations of symmetric matrices with a common diagonal.
These lie in an affine space of dimension `d choose 2`, so at most `1 + (d choose 2)`
of them are needed.
-/
import PuseyRudolph.SignLemma.Proj

open Matrix

namespace PuseyRudolph
namespace SignLemmaAux

variable {d : ℕ}

/-- Strictly upper triangular index pairs. -/
abbrev UpperPairs (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

lemma card_upperPairs_le (d : ℕ) : Fintype.card (UpperPairs d) ≤ d.choose 2 := by
  have hinj : Function.Injective (fun p : UpperPairs d =>
      (⟨s(p.1.1, p.1.2), by simpa [Sym2.mk_isDiag_iff] using p.2.ne⟩ :
        {z : Sym2 (Fin d) // ¬ z.IsDiag})) := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, e⟩, hce⟩ h
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hab.trans hce) (lt_irrefl _)
  have := Fintype.card_le_of_injective _ hinj
  rwa [Sym2.card_subtype_not_diag, Fintype.card_fin] at this

/-- Upper off-diagonal coordinates of a matrix. -/
def upc (X : Matrix (Fin d) (Fin d) ℝ) : UpperPairs d → ℝ := fun p => X p.1.1 p.1.2

lemma upc_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (G : ι → Matrix (Fin d) (Fin d) ℝ) :
    upc (∑ t ∈ s, c t • G t) = ∑ t ∈ s, c t • upc (G t) := by
  funext p
  simp [upc, Matrix.sum_apply, Finset.sum_apply]

lemma eq_of_upc_eq {X Y : Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, X j i = X i j)
    (hY : ∀ i j, Y j i = Y i j) (hdiag : ∀ i, X i i = Y i i) (h : upc X = upc Y) : X = Y := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact congr_fun h ⟨(i, j), hij⟩
  · exact hdiag i
  · rw [hX j i, hY j i]
    exact congr_fun h ⟨(j, i), hij⟩

/-- **Carathéodory reduction.** A convex combination of symmetric matrices with a common
diagonal can be rewritten as a convex combination with positive weights of at most
`1 + (d choose 2)` of them, all taken among those of positive weight. -/
theorem caratheodory_reduce {ι : Type*} [Fintype ι] (G : ι → Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → ℝ) (hGsymm : ∀ t i j, G t j i = G t i j) (hGdiag : ∀ t i, G t i i = a i)
    (c : ι → ℝ) (hc : c ∈ simplex ι) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (τ : Fin m → ι), m ≤ 1 + d.choose 2 ∧ (∀ k, 0 < w k) ∧
      ∑ k, w k = 1 ∧ (∀ k, 0 < c (τ k)) ∧ ∑ k, w k • G (τ k) = ∑ t, c t • G t := by
  classical
  set S : Set (UpperPairs d → ℝ) := (fun t => upc (G t)) '' {t | 0 < c t} with hSdef
  set T : Finset ι := Finset.univ.filter (fun t => 0 < c t) with hTdef
  have hzero : ∀ t, ¬ 0 < c t → c t = 0 := fun t ht => le_antisymm (not_lt.mp ht) (hc.1 t)
  have hT1 : ∑ t ∈ T, c t = 1 := by
    rw [hTdef, Finset.sum_filter_of_ne (fun t _ h => lt_of_le_of_ne (hc.1 t) (Ne.symm h)), hc.2]
  have hx : upc (∑ t, c t • G t) ∈ convexHull ℝ S := by
    have h1 : ∑ t ∈ T, c t • upc (G t) ∈ convexHull ℝ S := by
      refine (convex_convexHull ℝ S).sum_mem (fun t _ => hc.1 t) hT1 fun t ht => ?_
      refine subset_convexHull ℝ S ⟨t, ?_, rfl⟩
      exact (Finset.mem_filter.mp ht).2
    have h2 : ∑ t ∈ T, c t • upc (G t) = ∑ t, c t • upc (G t) := by
      rw [hTdef]
      refine Finset.sum_filter_of_ne fun t _ h => ?_
      by_contra hne
      exact h (by rw [hzero t hne, zero_smul])
    rwa [h2, ← upc_sum_smul] at h1
  obtain ⟨κ, hκ, z, w, hzS, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hz : ∀ k, ∃ t, 0 < c t ∧ upc (G t) = z k := fun k => hzS ⟨k, rfl⟩
  choose τ hτc hτz using hz
  have hcard : Fintype.card κ ≤ 1 + d.choose 2 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fintype_fun_eq_card] at h2
    have h3 := card_upperPairs_le d
    omega
  set e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun k => w (e.symm k), fun k => τ (e.symm k), hcard, fun k => hw _,
    ?_, fun k => hτc _, ?_⟩
  · rw [Equiv.sum_comp e.symm w]
    exact hw1
  · rw [Equiv.sum_comp e.symm (fun k => w k • G (τ k))]
    apply eq_of_upc_eq
    · intro i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hGsymm]
    · intro i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hGsymm]
    · intro i
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hGdiag, ← Finset.sum_mul,
        hw1, hc.2]
    · have h4 : ∑ k, w k • upc (G (τ k)) = ∑ k, w k • z k := by simp only [hτz]
      rw [upc_sum_smul, h4, hsum]

end SignLemmaAux
end PuseyRudolph
