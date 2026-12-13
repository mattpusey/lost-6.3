/-
The genericity point `ustar = 1 + Θ`, `Θ_p = (m(p) + 1)/q` with `m` an enumeration of the pairs
and `q` odd and large: all dyadic multiples of `ustar` are generic for the `J₁` triangulation.
-/
import PuseyRudolph.Topology.Model.Action
import PuseyRudolph.Topology.JOne

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-- An enumeration of the pairs of indices. -/
def idx (p : Fin d × Fin d) : ℕ := (finProdFinEquiv p : ℕ)

lemma idx_injective : Function.Injective (idx (d := d)) := fun _ _ h =>
  finProdFinEquiv.injective (Fin.ext h)

lemma idx_lt (p : Fin d × Fin d) : idx p < d * d := (finProdFinEquiv p).isLt

/-- The perturbation `Θ`. -/
noncomputable def Theta (q : ℕ) : Vec d := fun p => ((idx p : ℝ) + 1) / q

lemma norm_Theta_le (q : ℕ) (hq : 0 < q) : ‖(Theta q : Vec d)‖ ≤ (d * d : ℝ) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  rw [Real.norm_eq_abs, Theta, abs_of_nonneg (by positivity)]
  gcongr
  have := idx_lt p
  have : ((idx p : ℕ) : ℝ) + 1 ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast this
  simpa using this

/-- The genericity point `ustar = 1 + Θ`. -/
noncomputable def ustar (q : ℕ) : Vec d := eye + Theta q

lemma not_int_of_odd (q n : ℕ) (hq : q = 2 * n + 1) (a : ℕ) (c N k : ℤ) (hN0 : N ≠ 0)
    (hNq : |N| < q) : (2 : ℝ) ^ a * ((c : ℝ) + (N : ℝ) / q) ≠ k := by
  intro h
  have hq0 : (q : ℝ) ≠ 0 := by rw [hq]; positivity
  have h' : (2 : ℤ) ^ a * (c * q + N) = k * q := by
    have : (2 : ℝ) ^ a * ((c : ℝ) * q + N) = (k : ℝ) * q := by
      rw [← h]; field_simp
    exact_mod_cast this
  have hdvd : (q : ℤ) ∣ 2 ^ a * N := ⟨k - 2 ^ a * c, by linear_combination h'⟩
  have hcop : IsCoprime (q : ℤ) (2 ^ a) := by
    have : IsCoprime (q : ℤ) 2 := ⟨1, -(n : ℤ), by rw [hq]; push_cast; ring⟩
    exact this.pow_right
  have h2 := hcop.dvd_of_dvd_mul_left hdvd
  have h3 := Int.le_of_dvd (abs_pos.mpr hN0) ((dvd_abs _ _).mpr h2)
  linarith

lemma eye_int (p : Fin d × Fin d) :
    (eye : Vec d) p = (((if p.1 = p.2 then 1 else 0 : ℤ)) : ℝ) := by
  simp only [eye, ofMat_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma generic_ustar (q n : ℕ) (hq : q = 2 * n + 1) (hbig : 2 * (d * d) < q) (a : ℕ) :
    JOne.Generic (fun p : Fin d × Fin d => (2 : ℝ) ^ a * (ustar q : Vec d) p) := by
  have hq0 : (q : ℝ) ≠ 0 := by rw [hq]; positivity
  have hdq : (d * d : ℤ) < q := by
    have : (d * d : ℕ) < q := by omega
    exact_mod_cast this
  set e : Fin d × Fin d → ℤ := fun p => if p.1 = p.2 then 1 else 0 with he
  have hu : ∀ p : Fin d × Fin d, (ustar q : Vec d) p =
      (e p : ℝ) + ((idx p + 1 : ℤ) : ℝ) / q := by
    intro p
    rw [ustar, Pi.add_apply, eye_int, Theta]
    simp only [he]
    push_cast
    ring
  refine ⟨fun p m => ?_, fun p p' hpp' m => ⟨?_, ?_⟩⟩ <;> beta_reduce
  · rw [hu]
    refine not_int_of_odd q n hq a _ _ m (by positivity) ?_
    rw [abs_of_pos (by positivity)]
    have := idx_lt p
    have : (idx p : ℤ) < d * d := by exact_mod_cast this
    linarith
  · have : (2 : ℝ) ^ a * (ustar q : Vec d) p + (2 : ℝ) ^ a * (ustar q : Vec d) p' =
        (2 : ℝ) ^ a * (((e p + e p' : ℤ) : ℝ) + ((idx p + idx p' + 2 : ℤ) : ℝ) / q) := by
      rw [hu, hu]; push_cast; ring
    rw [this]
    refine not_int_of_odd q n hq a _ _ m (by positivity) ?_
    rw [abs_of_pos (by positivity)]
    have h1 := idx_lt p
    have h2 := idx_lt p'
    have h1' : (idx p : ℤ) < d * d := by exact_mod_cast h1
    have h2' : (idx p' : ℤ) < d * d := by exact_mod_cast h2
    have : (2 * (d * d) : ℤ) < q := by exact_mod_cast hbig
    linarith
  · have : (2 : ℝ) ^ a * (ustar q : Vec d) p - (2 : ℝ) ^ a * (ustar q : Vec d) p' =
        (2 : ℝ) ^ a * (((e p - e p' : ℤ) : ℝ) + (((idx p : ℤ) - idx p' : ℤ) : ℝ) / q) := by
      rw [hu, hu]; push_cast; ring
    rw [this]
    have hne : (idx p : ℤ) - idx p' ≠ 0 := by
      intro h
      apply hpp'
      apply idx_injective
      exact_mod_cast sub_eq_zero.1 h
    refine not_int_of_odd q n hq a _ _ m hne ?_
    have h1 := idx_lt p
    have h2 := idx_lt p'
    have h1' : (idx p : ℤ) < d * d := by exact_mod_cast h1
    have h2' : (idx p' : ℤ) < d * d := by exact_mod_cast h2
    rw [abs_lt]
    constructor <;> linarith

end PuseyRudolph.Model
