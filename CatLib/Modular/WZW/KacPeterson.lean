/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:44:53 +08:00
-/
module

public import CatLib.Modular.WZW.Alcove

/-! # The Kac–Peterson transform in Dynkin coordinates

The matrix uses the positive exponential and is normalized by
`(-i)^|Φ⁺| / √|P / (k + h∨) Q∨|`. All indices and lattice data are
constructed from the finite Dynkin type and level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier
open scoped Classical

variable (t : DynkinType) (k : ℕ)

/-- The exponent in the normalization. -/
def positiveCount := {i | (t.base ℝ).IsPos i}.ncard

/-- The linear Weyl group on the coweight realization of weights. -/
abbrev WeylGroup := Weyl (t.rootPairing ℝ)

/-- The finite group on which the unreduced Fourier transform acts. -/
abbrev LevelGroup := t.levelForm.GroupAt (t.shiftedLevel k)

noncomputable instance weylFintype : Fintype t.WeylGroup :=
  letI := finite_weyl (t.rootPairing ℝ)
  Fintype.ofFinite _

noncomputable instance groupFintype : Fintype (t.LevelGroup k) :=
  letI := t.levelForm.finite_groupAt (t.base ℝ) (t.shiftedLevel k) (t.shiftedLevel_pos k)
  Fintype.ofFinite _

/-- The normalized Kac–Peterson matrix, in CatLib's positive Fourier convention. -/
def normalizedS : Matrix (Weight t k) (Weight t k) ℂ :=
  (t.levelForm.matrix (t.base ℝ) (t.shiftedLevel k) t.positiveCount).submatrix
    (t.shiftedEquiv k) (t.shiftedEquiv k)

theorem normalizedS_apply (a b : Weight t k) :
    t.normalizedS k a b = weylScale (t.LevelGroup k) t.positiveCount *
      ∑ w : t.WeylGroup, sign (t.rootPairing ℝ) w * Complex.exp
        ((t.levelForm.form (w.val a.shifted) b.shifted / t.shiftedLevel k : ℝ) *
          (2 * (Real.pi : ℂ) * Complex.I)) := rfl

theorem normalizedS_symmetric (a b : Weight t k) :
    t.normalizedS k a b = t.normalizedS k b a := by
  let F := t.levelForm
  let P := t.rootPairing ℝ
  let := F.action
  let := F.quotientAction (t.shiftedLevel k)
  have hi (w : Weyl P) : sign P w⁻¹ = sign P w := by
    apply mul_right_cancel₀ (show sign P w ≠ 0 from (Group.isUnit w).map (sign P) |>.ne_zero)
    rw [← map_mul, inv_mul_cancel, map_one, sign_sq]
  exact congrArg (weylScale (t.LevelGroup k) t.positiveCount * ·)
    (kernel_symmetric (levelBicharacter F.form F.symmetric F.lattice (t.shiftedLevel k))
      (sign P) (levelBicharacter_invariant F.form F.symmetric F.lattice (t.shiftedLevel k)
        (fun _ _ => rfl) (fun w x y => F.invariant w x y))
      (levelBicharacter_symmetric F.form F.symmetric F.lattice (t.shiftedLevel k))
      hi (Submodule.Quotient.mk a.shifted) (Submodule.Quotient.mk b.shifted))

theorem normalizedS_unitary : t.normalizedS k ∈ Matrix.unitaryGroup _ ℂ := by
  let e := t.shiftedEquiv k
  let := Fintype.ofEquiv (Weight t k) e
  let S := t.levelForm.matrix (t.base ℝ) (t.shiftedLevel k) t.positiveCount
  have h : S ∈ Matrix.unitaryGroup _ ℂ :=
    t.levelForm.matrix_unitary (t.base ℝ) _ (t.shiftedLevel_pos k) _
  apply Matrix.mem_unitaryGroup_iff.mpr
  change S.submatrix e e * (star S).submatrix e e = 1
  rw [Matrix.submatrix_mul_equiv, Matrix.mem_unitaryGroup_iff.mp h, Matrix.submatrix_one_equiv]

theorem normalizedS_isUnit : IsUnit (t.normalizedS k) := by
  have h := t.normalizedS_unitary k
  exact ⟨⟨_, _, h.2, h.1⟩, rfl⟩

end CatLib.WZW.DynkinType
