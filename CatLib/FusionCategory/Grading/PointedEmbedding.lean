/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:58:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PointedEquivalence
public import CatLib.FusionCategory.Grading.CentralPointed
public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # Tannakian descent for central lines

A Tannakian pointed part of the center, fully faithful after
restriction, gives a central embedding of a finite pointed
representation category. The order of the recovered group is the
dimension of this pointed subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory FusionCenter FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass (Center C))]
local notation "Z" => invertibles ℂ (Center C)

theorem pointed_embedding (tan : (Z).Tannakian) (full : ((Z).property.ι ⋙ Center.forget C).Full) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H),
      (Nat.card H : ℝ) = (Z).fpDim ∧ IsPointedTensorCategory (C := FDRep ℂ H) ∧
      ∃ (J : FDRep ℂ H ⥤ Center C) (_ : J.Braided), J.Additive ∧ J.Linear ℂ ∧
        (J ⋙ Center.forget C).Full ∧ (J ⋙ Center.forget C).Faithful := by
  let := (Z).inheritedSymmetry tan.1
  obtain ⟨H,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep ℂ (Z).Category).mp
    (((Z).tannakian_iff tan.1).mp tan)
  let := Fintype.ofFinite H
  let : NeZero (Nat.card H : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ H
  have card : (Nat.card H : ℝ) = (Z).fpDim :=
    ((fusionGlobalFPDim_equivalence ℂ E.equiv).trans
      (FiniteGroupRepresentations.globalFPDim ℂ H)).symm
  have pt := (pointed_iff_of_monoidal_equivalence E.equiv).mp
    (invertibles_pointed ℂ (Center C))
  let J := E.symm.equiv.functor ⋙ (Z).property.ι
  let : (J ⋙ Center.forget C).Full :=
    inferInstanceAs (E.symm.equiv.functor ⋙ ((Z).property.ι ⋙ Center.forget C)).Full
  exact ⟨H,group,inferInstance,card,pt,J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

end CatLib.ClosedSimpleClasses
