/-
The discrete (piecewise-linear) degree argument: an equivariant homotopy on a cube from a model
map with a single free orbit of affine zeros to a zero-free map cannot exist, provided the
group acts freely on the zero set and the zero set avoids the boundary of the cube.
-/
import PuseyRudolph.Topology.JOne
import PuseyRudolph.Topology.Counting
import PuseyRudolph.Topology.Perturb
import PuseyRudolph.Topology.Discrete.Count
import PuseyRudolph.Topology.Discrete.Construct

/-!
The proof follows the elementary combinatorial argument replacing "Sard + compact 1-manifolds":
* `Discrete/Basic.lean`: compactness margins, convex hulls under affine isomorphisms;
* `Discrete/Setup.lean`: bundled hypotheses (`Discrete.Data`), the action on lattice points;
* `Discrete/Lattice.lean`: margins and mesh (`Discrete.Params`), cells in the box, the active
  set, and the full configuration (`Discrete.Config`);
* `Discrete/Construct.lean`: existence of `Params` (compactness) and of `Config` (the spatial
  cell of the model zero, stability margins, generic equivariant perturbation);
* `Discrete/Count.lean`: verification of the hypotheses of the equivariant parity count and
  identification of the boundary zero facets with one free orbit, giving `2 |G| ∣ |G|`.
-/

namespace PuseyRudolph

/-- **Discrete degree argument.**  Let the finite group `G` act on `ℝ^κ₀` by signed coordinate
permutations and on the `|κ₀|`-dimensional space `V` through the representation `ρ`.  There is
no map `H : ℝ^κ₀ × [0,1] → V`, continuous on `[-R,R]^κ₀ × [0,1]` and equivariant, such that
* `H(·, 1)` has no zero on the cube;
* the zeros of `H` on `cube × [0,1]` avoid the boundary of the cube, and `G` acts freely on
  them;
* `H(·, 0)` is exactly the affine isomorphism `u ↦ L (u - ustar)` near `ustar`, its only
  zeros on the cube are the points `g • ustar`, and all dyadic multiples of `ustar` are in
  general position with respect to the `J₁` triangulation. -/
theorem discrete_degree_contradiction
    {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀] [Nonempty κ₀]
    {G : Type*} [Group G] [Fintype G] [MulAction G (κ₀ → ℝ)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = Fintype.card κ₀)
    (ρ : Representation ℝ G V)
    (hsp : ∀ g : G, ∃ (e : Equiv.Perm κ₀) (ε : κ₀ → ℤˣ), ∀ (u : κ₀ → ℝ) (i : κ₀),
      (g • u) i = (((ε i : ℤˣ) : ℤ) : ℝ) * u (e i))
    (R : ℕ) (H : (κ₀ → ℝ) → ℝ → V)
    (hcont : ContinuousOn (Function.uncurry H)
      ({u : κ₀ → ℝ | ∀ i, |u i| ≤ R} ×ˢ Set.Icc (0 : ℝ) 1))
    (hequiv : ∀ (g : G) (u : κ₀ → ℝ) (s : ℝ), H (g • u) s = ρ g (H u s))
    (htop : ∀ u : κ₀ → ℝ, (∀ i, |u i| ≤ R) → H u 1 ≠ 0)
    (hbdry : ∀ (u : κ₀ → ℝ) (s : ℝ), (∀ i, |u i| ≤ R) → s ∈ Set.Icc (0 : ℝ) 1 → H u s = 0 →
      ∀ i, |u i| < R)
    (hfree : ∀ (u : κ₀ → ℝ) (s : ℝ), (∀ i, |u i| ≤ R) → s ∈ Set.Icc (0 : ℝ) 1 → H u s = 0 →
      ∀ g : G, g • u = u → g = 1)
    (ustar : κ₀ → ℝ) (L : (κ₀ → ℝ) ≃ₗ[ℝ] V) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hmodel : ∀ u : κ₀ → ℝ, (∀ i, |u i - ustar i| < r₀) → H u 0 = L (u - ustar))
    (hzero : ∀ u : κ₀ → ℝ, (∀ i, |u i| ≤ R) → H u 0 = 0 → ∃ g : G, u = g • ustar)
    (hgen : ∀ a : ℕ, JOne.Generic (fun i => (2 : ℝ) ^ a * ustar i))
    (hstar : ∀ i, |ustar i| < R) : False := by
  choose perm sgn hsp' using hsp
  let _ : MulAction G (Option κ₀ → ℤ) := Discrete.xAction perm sgn hsp'
  let D : Discrete.Data κ₀ G V :=
    { hV := hV, ρ := ρ, perm := perm, sgn := sgn, hsp := hsp', hX := fun _ _ => rfl, R := R,
      H := H, hcont := hcont, hequiv := hequiv, htop := htop, hbdry := hbdry, hfree := hfree,
      ustar := ustar, L := L, r₀ := r₀, hr₀ := hr₀, hmodel := hmodel, hzero := hzero,
      hgen := hgen, hstar := hstar }
  obtain ⟨P⟩ := D.exists_params
  obtain ⟨C⟩ := P.exists_config
  exact C.false

end PuseyRudolph
