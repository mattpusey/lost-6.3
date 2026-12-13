/-
Generic equivariant perturbations and stability of "the origin is in the hull".
-/
import Mathlib

namespace PuseyRudolph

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
  sorry

/-- Linearly independent vectors do not have the origin in their convex hull. -/
theorem zero_notMem_convexHull_of_linearIndependent
    {V : Type*} [AddCommGroup V] [Module ℝ V] {X : Type*} (y : X → V) (S : Set X)
    (h : LinearIndependent ℝ (fun x : S => y x)) :
    (0 : V) ∉ convexHull ℝ (y '' S) := by
  sorry

/-- **Stability.**  If the origin lies in the interior of the convex hull of finitely many
vectors, it still lies in the convex hull after a sufficiently small perturbation of the
vectors. -/
theorem exists_pos_forall_zero_mem_convexHull
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι] (y : ι → V)
    (h : (0 : V) ∈ interior (convexHull ℝ (Set.range y))) :
    ∃ ε > 0, ∀ y' : ι → V, (∀ i, ‖y' i - y i‖ < ε) →
      (0 : V) ∈ convexHull ℝ (Set.range y') := by
  sorry

/-- If the origin is not in the convex hull of finitely many vectors, this persists under
sufficiently small perturbations. -/
theorem exists_pos_forall_zero_notMem_convexHull
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι] (y : ι → V)
    (h : (0 : V) ∉ convexHull ℝ (Set.range y)) :
    ∃ ε > 0, ∀ y' : ι → V, (∀ i, ‖y' i - y i‖ < ε) →
      (0 : V) ∉ convexHull ℝ (Set.range y') := by
  sorry

end PuseyRudolph
