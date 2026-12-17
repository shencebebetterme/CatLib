/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:16:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.PerronTwistAtoms
public import CatLib.Classification.RankFour.QuarticSpectra

/-! # Labeled ordinary and signed atoms for the quartic twist measure -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open SelfDualSphericalization IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] forgetMonoidal centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

-- Retain the original argument names for existing callers.
set_option linter.unusedVariables false in
/-- For quartic Perron dimension the sixteen forced central simples have
explicit twists and weights, even when the intrinsic dimension has
coinciding Galois conjugates. The two Boolean indices select translation
by the central sign and the signed character respectively. -/
theorem quartic_twist_atoms (e : Fin 4 ≃ SimpleClass C) (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ))
    (distinct : Function.Injective (fun i => τ i (fusionGlobalFPDim (C := C) ℂ : ℂ))) :
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let E := signedSquaredDimension sd
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    ∃ a : Bool × (Bool × Fin 4) ↪ SimpleClass (Center (Cover sd)), ∀ t s i,
      centerWeight (coverPivotal sd) (a (t,s,i)) = (2 * τ i (if s then E else D))⁻¹ ^ 2 ∧
      twistScalar ℂ r (a (t,s,i)) = if t && s then -1 else 1 := by
  exact perron_twist_atoms sd τ distinct

end CatLib.RankFour
