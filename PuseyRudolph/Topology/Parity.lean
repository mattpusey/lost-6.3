/-
Parity lemma for the "door in, door out" argument: `n + 2` points in general position in an
`n`-dimensional real vector space have an even number (0 or 2) of facets whose convex hull
contains the origin.
-/
import Mathlib

namespace PuseyRudolph

/-- Let `y : ι → V` be `finrank V + 2` vectors such that the origin is not in the convex hull
of the images of any `finrank V` (or fewer) indices. Then the number of indices `j` such that
the origin lies in the convex hull of the other `finrank V + 1` vectors is even
(in fact it is `0` or `2`). -/
theorem even_ncard_zero_facets {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ V + 2) (y : ι → V)
    (hgen : ∀ S : Finset ι, S.card ≤ Module.finrank ℝ V →
      (0 : V) ∉ convexHull ℝ (y '' (S : Set ι))) :
    Even {j : ι | (0 : V) ∈ convexHull ℝ (y '' {i | i ≠ j})}.ncard := by
  sorry

end PuseyRudolph
