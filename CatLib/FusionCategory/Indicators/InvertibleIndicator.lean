/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherRotationIndicator
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Indicators of tensor-invertible objects

An invertible simple has a nonzero indicator precisely in the positive
degrees in which its tensor power is the unit. In those degrees the rotation
acts on a line, and its trace is a root of unity of the same order bound.
This supplies the invertible-object input to Proposition 4.6 of the rank-four
classification.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
namespace CatLib

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

theorem simple_tensorPower_of_invertible (X : C) (h : IsTensorInvertible X) :
    ∀ n, Simple (tensorPowerObject X n)
  | 0 => FusionCategory.simpleUnit ℂ
  | n+1 => by
    let := h.isEquivalence_tensorLeft
    let := simple_tensorPower_of_invertible X h n
    exact simple_obj (tensorLeft X) _

/-- The rotation trace vanishes off the tensor order of an invertible object,
and its degree-th power equals one when that tensor power is the unit. -/
theorem invertible_rotation_indicator (p : PivotalStructure C) (X : C) (hX : IsTensorInvertible X) (n : ℕ) :
    let H := (𝟙_ C ⟶ tensorPowerObject X (n+1))
    let ν := LinearMap.trace ℂ H (cyclicRotationLinear ℂ p X n)
    (Nonempty (𝟙_ C ≅ tensorPowerObject X (n+1)) → ν^(n+1) = 1) ∧
      (¬Nonempty (𝟙_ C ≅ tensorPowerObject X (n+1)) → ν = 0) := by
  classical
  intro H ν
  let T := cyclicRotationLinear ℂ p X n
  let := simple_tensorPower_of_invertible X hX (n+1)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have dim := finrank_hom_simple_simple ℂ (𝟙_ C) (tensorPowerObject X (n+1))
  constructor
  · intro h
    have one : Module.finrank ℂ H = 1 := by simpa [H,h] using dim
    obtain ⟨x,nz,span⟩ := (finrank_eq_one_iff').mp one
    obtain ⟨z,hz⟩ := span (T x)
    have scalar : T = z • LinearMap.id := by
      ext y
      obtain ⟨a,rfl⟩ := span y
      simp [← hz, smul_comm a z]
    have ev : T.HasEigenvector z x := ⟨Module.End.mem_eigenspace_iff.mpr hz.symm,nz⟩
    have root : z^(n+1) = 1 := by
      apply smul_left_injective ℂ nz
      simpa only [cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)), T,
        Module.End.one_apply, one_smul] using (ev.pow_apply (n+1)).symm
    change LinearMap.trace ℂ H T ^ (n+1) = 1
    simpa [scalar, LinearMap.trace_id, one] using root
  · intro h
    have zero : Module.finrank ℂ H = 0 := by simpa [H,h] using dim
    let : Subsingleton H := Module.finrank_zero_iff.mp zero
    have eq : T = 0 := Subsingleton.elim _ _
    change LinearMap.trace ℂ H T = 0
    rw [eq, map_zero]

end CatLib
