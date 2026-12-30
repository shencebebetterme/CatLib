/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:12:15 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Pairs
public import CatLib.FusionCategory.SuperWitt.Hom
public import CatLib.FusionCategory.SuperWitt.PointedFactorization
public import CatLib.FusionCategory.Witt.WeakGeneration

/-! # Self-reverse classes modulo the pointed image -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open DeligneTensorProduct
attribute [local instance] fusionProductCategory

def pointedImage : AddSubgroup (SuperWittGroup ℂ) :=
  (Witt.pointedSubgroup ℂ).map (baseChange ℂ)

theorem pointed_mem (Y : Model ℂ) (pt : IsPointedTensorCategory (C:=Y.C)) :
    classOf Y ∈ pointedImage := by
  let := SimpleClass.fintype ℂ Y.C
  obtain ⟨S,nd,u,⟨e⟩⟩ := Y.base.exists_pointed_factorization pt
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  let V := Witt.ofCategory ℂ S.Category nd
  refine ⟨Witt.classOf V,AddSubgroup.subset_closure ⟨V,u,rfl⟩,?_⟩
  rw [baseChange_classOf]
  exact of_equivalence ((braidedSwap ℂ S.Category (SVec ℂ)).trans e)

theorem self_reverse_class (Y : Model ℂ) (an : IsCompletelyAnisotropic ℂ Y.C)
    (e : LinearBraidedEquivalence ℂ Y.C Y.reverse.C) :
    classOf Y ∈ pointedImage ⊔ orderTwo := by
  let := SimpleClass.fintype ℂ Y.C
  rw [decomposition Y (no_tannakian Y an)]
  apply AddSubgroup.add_mem_sup _ (reversal_sum Y an e)
  rw [pieceClass_eq Y (no_tannakian Y an) (center_le_pointed Y)]
  exact pointed_mem _ (invertibles_pointed ℂ Y.C)

end CatLib.SuperWitt
