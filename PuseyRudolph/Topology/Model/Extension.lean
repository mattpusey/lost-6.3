/-
The competitor map: extend `F` from `O(d)` to all matrices (Tietze), make it equivariant by
averaging over `W`, project onto symmetric zero-diagonal matrices, and pair it with `MᵀM - 1`.
-/
import PuseyRudolph.Topology.Model.ModelMap

open Matrix

namespace PuseyRudolph.Model

variable {d : ℕ}

/-- Symmetric matrices with zero diagonal, inside `Vec d`. -/
def Esub (d : ℕ) : Submodule ℝ (Vec d) where
  carrier := {a | (∀ i j, a (j, i) = a (i, j)) ∧ ∀ i, a (i, i) = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun i j => by simp [hx1 i j, hy1 i j], fun i => by simp [hx2 i, hy2 i]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    exact ⟨fun i j => by simp [hx1 i j], fun i => by simp [hx2 i]⟩

lemma conjL_mem_Esub (g : W d) {a : Vec d} (ha : a ∈ Esub d) : conjL g a ∈ Esub d := by
  obtain ⟨π, s, h⟩ := exists_P g
  obtain ⟨ha1, ha2⟩ := ha
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [conjL_apply_signed g h, ha1]; ring
  · simp only [conjL_apply_signed g h, ha2]; ring

lemma projE_mem_Esub (a : Vec d) : projE a ∈ Esub d :=
  ⟨projE_symm a, projE_diag a⟩

/-- The orthogonal matrices, as a subset of `Vec d`. -/
def Ovec (d : ℕ) : Set (Vec d) := {u | (toMat u)ᵀ * toMat u = 1}

lemma isClosed_Ovec : IsClosed (Ovec d) :=
  isClosed_eq (continuous_toMat.matrix_transpose.matrix_mul continuous_toMat) continuous_const

lemma mem_Ovec_iff (u : Vec d) :
    u ∈ Ovec d ↔ toMat u ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff']; rfl

lemma smul_mem_Ovec (g : W d) {u : Vec d} (hu : u ∈ Ovec d) : g • u ∈ Ovec d := by
  show (toMat (g • u))ᵀ * toMat (g • u) = 1
  rw [toMat_smulW, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (toMat u)ᵀ, hu, Matrix.one_mul, P_mul_transpose]

section Extension

variable (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)

theorem exists_equivariant_extension
    (hcont : ContinuousOn F (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)))
    (hsym : ∀ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, (F U).IsSymm ∧ ∀ i, F U i i = 0)
    (hequiv : ∀ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (π : Equiv.Perm (Fin d))
      (s : Fin d → ℤˣ), F (U * signedPerm π s) = (signedPerm π s)ᵀ * F U * signedPerm π s) :
    ∃ Fh : Vec d → Vec d, Continuous Fh ∧ (∀ u, Fh u ∈ Esub d) ∧
      (∀ (g : W d) u, Fh (g • u) = conjL g (Fh u)) ∧
      (∀ u ∈ Ovec d, Fh u = ofMat (F (toMat u))) := by
  -- Tietze extension
  have hc : ContinuousOn (fun u : Vec d => ofMat (F (toMat u))) (Ovec d) :=
    continuous_ofMat.comp_continuousOn
      (hcont.comp continuous_toMat.continuousOn fun u hu => (mem_Ovec_iff u).1 hu)
  let f : C(Ovec d, Vec d) := ⟨_, hc.domRestrict⟩
  obtain ⟨Ft, hFt⟩ := ContinuousMap.exists_restrict_eq isClosed_Ovec f
  have hFtO : ∀ u ∈ Ovec d, Ft u = ofMat (F (toMat u)) := fun u hu => by
    have := DFunLike.congr_fun hFt ⟨u, hu⟩
    simpa [f] using this
  -- equivariance of `F` on `O(d)`, in the left-action form
  have hF : ∀ u ∈ Ovec d, ∀ g : W d, Ft (g • u) = conjL g (ofMat (F (toMat u))) := by
    intro u hu g
    rw [hFtO _ (smul_mem_Ovec g hu), toMat_smulW, ← P_inv]
    obtain ⟨π, s, h⟩ := exists_P g⁻¹
    rw [h, hequiv _ ((mem_Ovec_iff u).1 hu), ← h, P_inv, transpose_transpose, conjL_apply,
      toMat_ofMat]
  -- averaging
  let c : ℝ := (Fintype.card (W d) : ℝ)⁻¹
  refine ⟨fun u => c • ∑ g : W d, conjL g⁻¹ (projE (Ft (g • u))), ?_, ?_, ?_, ?_⟩
  · have : Continuous fun u : Vec d => ∑ g : W d, conjL g⁻¹ (projE (Ft (g • u))) :=
      continuous_finsetSum Finset.univ fun g _ => (continuous_conjL g⁻¹).comp
        (continuous_projE.comp (Ft.continuous.comp (continuous_smulW g)))
    exact this.const_smul c
  · intro u
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
    exact conjL_mem_Esub _ (projE_mem_Esub _)
  · intro h u
    simp only [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    have e : h * (g * h)⁻¹ = g⁻¹ := by group
    simp only [Equiv.coe_mulRight, mul_smul, ← conjL_mul, e]
  · intro u hu
    have hterm : ∀ g : W d, conjL g⁻¹ (projE (Ft (g • u))) = ofMat (F (toMat u)) := by
      intro g
      rw [hF u hu g, projE_conjL, conjL_inv_conjL]
      obtain ⟨h1, h2⟩ := hsym _ ((mem_Ovec_iff u).1 hu)
      refine projE_of_mem _ (fun i j => ?_) (fun i => h2 i)
      simpa using congrFun (congrFun h1 i) j
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

end Extension

end PuseyRudolph.Model
