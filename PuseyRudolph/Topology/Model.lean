/-
The orthogonal-group zero theorem (page 4 of the paper; Musin's Theorem 1.1 with `k = d`),
proved by applying the discrete degree argument to the homotopy from the model map
`M ↦ (MᵀM - 1, off(MᵀΛM))` to `M ↦ (MᵀM - 1, F̂(M))` on a neighbourhood of `O(d)` in the
space of all matrices.

The ingredients live in `PuseyRudolph/Topology/Model/`:
* `SignedPerm`, `Action`: the group `W` of signed permutation matrices and its action
  `g • M = M Pᵀ` on `Vec d = ℝ^(Fin d × Fin d)`;
* `Target`: the target `V = Sym × E` with the conjugation representation;
* `ModelMap`, `Zeros`: the model map `Φ₀`, its linearisation `L` and its zeros;
* `Cutoff`: the modified model map `Ψ`, exactly affine near `1` with a single free orbit of
  zeros;
* `Extension`: the equivariant extension `F̂` of `F` (Tietze + averaging);
* `Generic`: the genericity point `1 + Θ`.
-/
import PuseyRudolph.Defs
import PuseyRudolph.Topology.Discrete
import PuseyRudolph.Topology.Model.Cutoff
import PuseyRudolph.Topology.Model.Extension
import PuseyRudolph.Topology.Model.Generic

open Matrix

namespace PuseyRudolph

open Model

/-- **The orthogonal-group zero theorem.** -/
theorem orthogonalZeroProperty (d : ℕ) : OrthogonalZeroProperty d := by
  intro F hcont hsym hequiv
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
  by_contra hnz
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, hd⟩, ⟨0, hd⟩)⟩
  /- The competitor `Φ₁(M) = (MᵀM - 1, F̂(M))`. -/
  obtain ⟨Fh, hFc, hFmem, hFeq, hFO⟩ := exists_equivariant_extension F hcont hsym hequiv
  let phi1 : Vec d → V d := fun u =>
    ⟨(ofMat ((toMat u)ᵀ * toMat u - 1), Fh u), ofMat_symm (gram_symm _), (hFmem u).1,
      (hFmem u).2⟩
  have hphi1_fst : ∀ u, ((phi1 u : V d) : Vec d × Vec d).1 = ((phi0 u : V d) : Vec d × Vec d).1 :=
    fun u => rfl
  have hphi1c : Continuous phi1 := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_ofMat.comp
      ((continuous_toMat.matrix_transpose.matrix_mul continuous_toMat).sub continuous_const)).prodMk
      hFc
  have hphi1eq : ∀ (g : W d) u, phi1 (g • u) = rho d g (phi1 u) := by
    intro g u
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · have := congrArg (fun v : V d => (v : Vec d × Vec d).1) (phi0_smul g u)
      exact this
    · exact hFeq g u
  have hphi1ne : ∀ u, phi1 u ≠ 0 := by
    intro u hu
    have h1 := congrArg (fun v : V d => (v : Vec d × Vec d).1) hu
    have h2 := congrArg (fun v : V d => (v : Vec d × Vec d).2) hu
    simp only [phi1, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, ofMat_eq_zero_iff,
      sub_eq_zero] at h1 h2
    have hO : u ∈ Ovec d := h1
    rw [hFO u hO, ofMat_eq_zero_iff] at h2
    exact hnz ⟨toMat u, (mem_Ovec_iff u).1 hO, h2⟩
  /- Constants. -/
  obtain ⟨K, hK0, hK⟩ := exists_bound_Leq_symm (d := d)
  obtain ⟨C, hC0, hC⟩ := exists_bound_Qv (d := d)
  set r : ℝ := 1 / (4 + 4 * (K * C)) with hrdef
  have hKC0 : 0 ≤ K * C := mul_nonneg hK0 hC0
  have hr : 0 < r := by positivity
  have hr' : r ≤ 1 / 4 := by
    rw [hrdef]; gcongr; linarith
  have hKC : K * C * r < 1 / 2 := by
    rw [hrdef, mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * ((d : ℝ) * d) / r + 2 * ((d : ℝ) * d))
  set q : ℕ := 2 * n + 1 with hqdef
  have hq0 : 0 < q := by omega
  have hqR : (q : ℝ) = 2 * n + 1 := by rw [hqdef]; push_cast; ring
  have hdd : (0 : ℝ) ≤ (d : ℝ) * d := by positivity
  have hbig : 2 * (d * d) < q := by
    have h1 : (2 * ((d : ℝ) * d)) < n := by
      have : 0 ≤ 4 * ((d : ℝ) * d) / r := by positivity
      linarith
    have h2 : 2 * (d * d) < n := by exact_mod_cast h1
    omega
  set Θ : Vec d := Theta q with hΘdef
  have hΘ : ‖Θ‖ < r / 4 := by
    refine (norm_Theta_le q hq0).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 4 * ((d : ℝ) * d) / r < q := by rw [hqR]; linarith
    rw [div_lt_iff₀ hr] at h1
    linarith
  set us : Vec d := ustar q with husdef
  have hus : us = eye + Θ := rfl
  /- The homotopy. -/
  let Ψ : Vec d → V d := psi r Θ
  let H : Vec d → ℝ → V d := fun u s => (1 - s) • Ψ u + s • phi1 u
  have hHc : Continuous (Function.uncurry H) := by
    show Continuous fun p : Vec d × ℝ => (1 - p.2) • Ψ p.1 + p.2 • phi1 p.1
    exact ((continuous_const.sub continuous_snd).smul
      ((continuous_psi r Θ).comp continuous_fst)).add
      (continuous_snd.smul (hphi1c.comp continuous_fst))
  have hHeq : ∀ (g : W d) (u : Vec d) (s : ℝ), H (g • u) s = rho d g (H u s) := by
    intro g u s
    simp only [H, Ψ, psi_smul, hphi1eq, map_add, map_smul]
  /- Zeros of the homotopy are orthogonal or close to a signed permutation matrix. -/
  have hzeros : ∀ (u : Vec d) (s : ℝ), H u s = 0 →
      u ∈ Ovec d ∨ ∃ g : W d, ‖g • u - eye‖ < r := by
    intro u s hu
    by_cases hfar : ∀ g : W d, r ≤ ‖g • u - eye‖
    · left
      have h1 := congrArg (fun v : V d => (v : Vec d × Vec d).1) hu
      simp only [H, Ψ, psi_far r Θ hr u hfar, Submodule.coe_add, Submodule.coe_smul,
        Prod.fst_add, Prod.smul_fst, hphi1_fst, ZeroMemClass.coe_zero, Prod.fst_zero] at h1
      rw [← add_smul, sub_add_cancel, one_smul] at h1
      simp only [coe_phi0, ofMat_eq_zero_iff, sub_eq_zero] at h1
      exact h1
    · right
      by_contra hcon
      exact hfar fun g => not_lt.1 fun h => hcon ⟨g, h⟩
  have hR : ((2 : ℕ) : ℝ) = 2 := by norm_num
  exact discrete_degree_contradiction (κ₀ := Fin d × Fin d) (G := W d) (V := V d)
    finrank_V (rho d) smul_apply_signed 2 H hHc.continuousOn hHeq
    (fun u _ => by
      simp only [H, sub_self, zero_smul, one_smul, zero_add]
      exact hphi1ne u)
    (fun u s _ _ hu p => by
      rw [hR]
      rcases hzeros u s hu with hO | ⟨g, hg⟩
      · have := abs_le_one_of_orth (toMat u) hO p.1 p.2
        simp only [toMat_apply] at this
        linarith
      · have h1 : ‖u‖ < 2 := by
          rw [← norm_smulW g u]
          have := norm_add_le (g • u - eye) eye
          rw [sub_add_cancel] at this
          linarith [norm_eye_le (d := d)]
        exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm u p).trans_lt h1)
    (fun u s _ _ hu h hh => by
      rcases hzeros u s hu with hO | ⟨g, hg⟩
      · exact eq_one_of_smul_eq_of_orth h u hO hh
      · have h1 : (g * h * g⁻¹) • (g • u) = g • u := by
          rw [mul_smul, mul_smul, inv_smul_smul, hh]
        have h2 := eq_one_of_smul_eq_of_near (g * h * g⁻¹) (g • u) (by linarith) h1
        calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
          _ = 1 := by rw [h2]; group)
    us Leq (r / 4) (by positivity)
    (fun u hu => by
      have h1 : ‖u - us‖ < r / 4 := by
        rw [pi_norm_lt_iff (by positivity)]
        intro p
        rw [Real.norm_eq_abs]
        exact hu p
      have h2 : ‖u - eye‖ ≤ r / 2 := by
        have : u - eye = (u - us) + Θ := by rw [hus]; abel
        rw [this]
        linarith [norm_add_le (u - us) Θ]
      simp only [H, sub_zero, one_smul, zero_smul, add_zero, Ψ]
      rw [psi_model r Θ hr hr' u h2, Leq_apply, hus, sub_sub])
    (fun u _ hu => by
      simp only [H, sub_zero, one_smul, zero_smul, add_zero, Ψ] at hu
      exact psi_eq_zero r Θ hr hr' hK0 hC0 hK hC hKC hΘ u hu)
    (fun a => generic_ustar q n hqdef hbig a)
    (fun p => by
      rw [hR]
      have h1 : ‖us‖ < 2 := by
        rw [hus]
        linarith [norm_add_le (eye : Vec d) Θ, norm_eye_le (d := d)]
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm us p).trans_lt h1)

end PuseyRudolph
