/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:47:49 +08:00
-/
module

public import CatLib.Classification.RankFour.PositivePerronRestriction

/-! # Signed integral coordinates of the ordinary Perron constituent -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization
open CharacterProjector InducedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The central Perron constituent of the induced unit has relative dimension
E/D. Its restriction gives an integral signed expression with unit coefficient
one. No dimension-field or cutoff assumption enters. -/
theorem perron_signed_restriction (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) :
    ∃ w : Fin 4 → ℤ,w 0=1 ∧
      (∑ i,(w i:ℂ)*positiveLiftDimension sd (e i)) =
        signedSquaredDimension sd/(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
  obtain ⟨w,h0,dim,_⟩ := perron_signed_restriction_positive sd e hu
  exact ⟨w,h0,dim⟩

end CatLib.RankFour
