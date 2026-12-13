/-
Set-up for the discrete degree argument: the bundled hypotheses, the action of the group on
space-time lattice points, the scaled lattice, the cells inside the box and the active set.
-/
import PuseyRudolph.Topology.JOne
import PuseyRudolph.Topology.Counting
import PuseyRudolph.Topology.Perturb
import PuseyRudolph.Topology.Discrete.Basic

set_option linter.unusedSectionVars false

namespace PuseyRudolph.Discrete

open JOne

section TPerm

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]

/-- A signed permutation of the spatial coordinates, extended trivially to the time coordinate
`none`, acting on space-time lattice points. -/
def tperm (e : Equiv.Perm κ₀) (ε : κ₀ → ℤˣ) (x : Option κ₀ → ℤ) : Option κ₀ → ℤ :=
  sperm (Equiv.optionCongr e) (fun o => o.elim 1 ε) x

@[simp] theorem tperm_none (e : Equiv.Perm κ₀) (ε : κ₀ → ℤˣ) (x : Option κ₀ → ℤ) :
    tperm e ε x none = x none := by
  simp [tperm, sperm]

@[simp] theorem tperm_some (e : Equiv.Perm κ₀) (ε : κ₀ → ℤˣ) (x : Option κ₀ → ℤ) (i : κ₀) :
    tperm e ε x (some i) = ((ε i : ℤˣ) : ℤ) * x (some (e i)) := by
  simp [tperm, sperm]

theorem tperm_embed (e : Equiv.Perm κ₀) (ε : κ₀ → ℤˣ) (t : ℤ) (x : κ₀ → ℤ) :
    tperm e ε (embed t x) = embed t (sperm e ε x) := by
  funext o; cases o <;> simp [embed, sperm]

@[simp] theorem embed_none (t : ℤ) (x : κ₀ → ℤ) : embed t x none = t := rfl

@[simp] theorem embed_some (t : ℤ) (x : κ₀ → ℤ) (i : κ₀) : embed t x (some i) = x i := rfl

theorem embed_injective (t : ℤ) : Function.Injective (embed (κ₀ := κ₀) t) := by
  intro x x' h
  funext i
  have := congrFun h (some i)
  simpa using this

variable {G : Type*} [Group G]

set_option warn.classDefReducibility false in
/-- The action of `G` on space-time lattice points induced by a choice of signed permutations
representing the action on `ℝ^κ₀`. -/
def xAction [MulAction G (κ₀ → ℝ)] (perm : G → Equiv.Perm κ₀) (sgn : G → κ₀ → ℤˣ)
    (hsp : ∀ (g : G) (u : κ₀ → ℝ) (i : κ₀),
      (g • u) i = (((sgn g i : ℤˣ) : ℤ) : ℝ) * u (perm g i)) :
    MulAction G (Option κ₀ → ℤ) where
  smul g x := tperm (perm g) (sgn g) x
  one_smul x := by
    funext o
    cases o with
    | none => exact tperm_none _ _ _
    | some i =>
      have h := hsp 1 (fun j => (x (some j) : ℝ)) i
      rw [one_smul] at h
      change tperm (perm 1) (sgn 1) x (some i) = x (some i)
      rw [tperm_some]
      exact_mod_cast h.symm
  mul_smul g h x := by
    funext o
    cases o with
    | none =>
      change tperm (perm (g * h)) (sgn (g * h)) x none =
        tperm (perm g) (sgn g) (tperm (perm h) (sgn h) x) none
      simp
    | some i =>
      have h1 := hsp (g * h) (fun j => (x (some j) : ℝ)) i
      rw [mul_smul, hsp g, hsp h] at h1
      change tperm (perm (g * h)) (sgn (g * h)) x (some i) =
        tperm (perm g) (sgn g) (tperm (perm h) (sgn h) x) (some i)
      simp only [tperm_some]
      exact_mod_cast h1.symm

end TPerm

/-- The bundled hypotheses of the discrete degree argument, together with a choice of signed
permutations representing the action, and an action on space-time lattice points. -/
structure Data (κ₀ : Type*) [Fintype κ₀] [DecidableEq κ₀]
    (G : Type*) [Group G] [Fintype G] [MulAction G (κ₀ → ℝ)] [MulAction G (Option κ₀ → ℤ)]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  hV : Module.finrank ℝ V = Fintype.card κ₀
  ρ : Representation ℝ G V
  perm : G → Equiv.Perm κ₀
  sgn : G → κ₀ → ℤˣ
  hsp : ∀ (g : G) (u : κ₀ → ℝ) (i : κ₀), (g • u) i = (((sgn g i : ℤˣ) : ℤ) : ℝ) * u (perm g i)
  hX : ∀ (g : G) (x : Option κ₀ → ℤ), g • x = tperm (perm g) (sgn g) x
  R : ℕ
  H : (κ₀ → ℝ) → ℝ → V
  hcont : ContinuousOn (Function.uncurry H)
    ({u : κ₀ → ℝ | ∀ i, |u i| ≤ R} ×ˢ Set.Icc (0 : ℝ) 1)
  hequiv : ∀ (g : G) (u : κ₀ → ℝ) (s : ℝ), H (g • u) s = ρ g (H u s)
  htop : ∀ u : κ₀ → ℝ, (∀ i, |u i| ≤ R) → H u 1 ≠ 0
  hbdry : ∀ (u : κ₀ → ℝ) (s : ℝ), (∀ i, |u i| ≤ R) → s ∈ Set.Icc (0 : ℝ) 1 → H u s = 0 →
    ∀ i, |u i| < R
  hfree : ∀ (u : κ₀ → ℝ) (s : ℝ), (∀ i, |u i| ≤ R) → s ∈ Set.Icc (0 : ℝ) 1 → H u s = 0 →
    ∀ g : G, g • u = u → g = 1
  ustar : κ₀ → ℝ
  L : (κ₀ → ℝ) ≃ₗ[ℝ] V
  r₀ : ℝ
  hr₀ : 0 < r₀
  hmodel : ∀ u : κ₀ → ℝ, (∀ i, |u i - ustar i| < r₀) → H u 0 = L (u - ustar)
  hzero : ∀ u : κ₀ → ℝ, (∀ i, |u i| ≤ R) → H u 0 = 0 → ∃ g : G, u = g • ustar
  hgen : ∀ a : ℕ, JOne.Generic (fun i => (2 : ℝ) ^ a * ustar i)
  hstar : ∀ i, |ustar i| < R

namespace Data

variable {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]
  {G : Type*} [Group G] [Fintype G] [MulAction G (κ₀ → ℝ)] [MulAction G (Option κ₀ → ℤ)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (D : Data κ₀ G V)

include D

/-- The cube `[-R, R]^κ₀`. -/
def Cube : Set (κ₀ → ℝ) := {u | ∀ i, |u i| ≤ D.R}

/-- The domain `cube × [0,1]`. -/
def Dom : Set ((κ₀ → ℝ) × ℝ) := D.Cube ×ˢ Set.Icc (0 : ℝ) 1

/-- The homotopy as a function on `ℝ^κ₀ × ℝ`. -/
def F : (κ₀ → ℝ) × ℝ → V := Function.uncurry D.H

/-- The zero set of the homotopy in the domain. -/
def Zero : Set ((κ₀ → ℝ) × ℝ) := {p | p ∈ D.Dom ∧ D.F p = 0}

theorem F_apply (p : (κ₀ → ℝ) × ℝ) : D.F p = D.H p.1 p.2 := rfl

theorem mem_Dom {p : (κ₀ → ℝ) × ℝ} : p ∈ D.Dom ↔ (∀ i, |p.1 i| ≤ D.R) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

theorem continuousOn_F : ContinuousOn D.F D.Dom := D.hcont

theorem isCompact_Dom : IsCompact D.Dom := by
  have h : D.Cube = Set.pi Set.univ (fun _ => Set.Icc (-(D.R : ℝ)) D.R) := by
    ext u; simp only [Cube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have h2 : IsCompact D.Cube := by
    rw [h]; exact isCompact_univ_pi (fun _ => isCompact_Icc)
  exact h2.prod isCompact_Icc

theorem norm_sgn (g : G) (i : κ₀) : ‖(((D.sgn g i : ℤˣ) : ℤ) : ℝ)‖ = 1 := by
  rcases Int.units_eq_one_or (D.sgn g i) with h | h <;> simp [h]

theorem abs_sgn (g : G) (i : κ₀) : |(((D.sgn g i : ℤˣ) : ℤ) : ℝ)| = 1 := D.norm_sgn g i

theorem smul_sub_apply (g : G) (u v : κ₀ → ℝ) (i : κ₀) :
    (g • u - g • v) i = (((D.sgn g i : ℤˣ) : ℤ) : ℝ) * (u - v) (D.perm g i) := by
  simp only [Pi.sub_apply, D.hsp, mul_sub]

theorem norm_smul_sub (g : G) (u v : κ₀ → ℝ) : ‖g • u - g • v‖ = ‖u - v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [D.smul_sub_apply, norm_mul, D.norm_sgn, one_mul]
    exact norm_le_pi_norm (u - v) (D.perm g i)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have := norm_le_pi_norm (g • u - g • v) ((D.perm g).symm j)
    rw [D.smul_sub_apply, norm_mul, D.norm_sgn, one_mul, Equiv.apply_symm_apply] at this
    exact this

theorem continuous_smul (g : G) : Continuous (fun u : κ₀ → ℝ => g • u) := by
  have : (fun u : κ₀ → ℝ => g • u) =
      fun u i => (((D.sgn g i : ℤˣ) : ℤ) : ℝ) * u (D.perm g i) :=
    funext fun u => funext fun i => D.hsp g u i
  rw [this]
  exact continuous_pi fun i => continuous_const.mul (continuous_apply _)

theorem abs_smul_apply (g : G) (u : κ₀ → ℝ) (i : κ₀) : |(g • u) i| = |u (D.perm g i)| := by
  rw [D.hsp, abs_mul, D.abs_sgn, one_mul]

theorem smul_mem_Cube {g : G} {u : κ₀ → ℝ} (hu : u ∈ D.Cube) : g • u ∈ D.Cube := by
  intro i
  rw [D.abs_smul_apply]
  exact hu _

theorem smul_mem_Zero (g : G) {z : (κ₀ → ℝ) × ℝ} (hz : z ∈ D.Zero) :
    ((g • z.1, z.2) : (κ₀ → ℝ) × ℝ) ∈ D.Zero := by
  obtain ⟨⟨hc, hs⟩, h0⟩ := hz
  refine ⟨⟨D.smul_mem_Cube hc, hs⟩, ?_⟩
  change D.H (g • z.1) z.2 = 0
  rw [D.hequiv]
  change D.ρ g (D.F z) = 0
  rw [h0, map_zero]

theorem ustar_mem_Zero : ((D.ustar, 0) : (κ₀ → ℝ) × ℝ) ∈ D.Zero := by
  refine ⟨⟨fun i => (D.hstar i).le, by simp⟩, ?_⟩
  change D.H D.ustar 0 = 0
  rw [D.hmodel D.ustar (fun i => by simpa using D.hr₀), sub_self, map_zero]

theorem smulX_none (g : G) (x : Option κ₀ → ℤ) : (g • x) none = x none := by
  rw [D.hX]; exact tperm_none _ _ _

theorem smulX_some (g : G) (x : Option κ₀ → ℤ) (i : κ₀) :
    (g • x) (some i) = ((D.sgn g i : ℤˣ) : ℤ) * x (some (D.perm g i)) := by
  rw [D.hX]; exact tperm_some _ _ _ _

theorem smul_embed (g : G) (t : ℤ) (x : κ₀ → ℤ) :
    g • embed t x = embed t (sperm (D.perm g) (D.sgn g) x) := by
  rw [D.hX]; exact tperm_embed _ _ _ _

/-- Scaled spatial lattice points transform by the given action. -/
theorem sperm_div (g : G) (x : κ₀ → ℤ) (c : ℝ) :
    (fun i => ((sperm (D.perm g) (D.sgn g) x i : ℤ) : ℝ) / c) = g • (fun i => (x i : ℝ) / c) := by
  funext i
  rw [D.hsp]
  simp only [sperm, Int.cast_mul]
  ring

theorem smulX_div (g : G) (x : Option κ₀ → ℤ) (c : ℝ) :
    (fun i => (((g • x) (some i) : ℤ) : ℝ) / c) = g • (fun i => (x (some i) : ℝ) / c) := by
  funext i
  rw [D.hsp, D.smulX_some]
  simp only [Int.cast_mul]
  ring

/-- The image of a cell of the space-time triangulation under the action is again a cell. -/
theorem exists_verts_eq_image_smul (g : G) (c : Cell (Option κ₀)) :
    ∃ c' : Cell (Option κ₀), c'.verts = c.verts.image (fun x => g • x) := by
  obtain ⟨c', hc'⟩ := c.exists_verts_eq_image_sperm (Equiv.optionCongr (D.perm g))
    (fun o => o.elim 1 (D.sgn g))
  refine ⟨c', ?_⟩
  rw [hc']
  congr 1
  funext x
  rw [D.hX]
  rfl

end Data

end PuseyRudolph.Discrete
