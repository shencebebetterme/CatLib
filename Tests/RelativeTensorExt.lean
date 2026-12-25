/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:33:38 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Tensor duality for relative Ext -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
    {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U) [U.Additive] [U.Faithful]
    [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] (k : Type*) [CommRing k]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [MonoidalLinear k C] [MonoidalCategory D] [U.Monoidal] (X Y : C) (n : ℕ) :
    CatLib.Bar.relativeExt a X k Y n ≃ₗ[k] CatLib.Bar.relativeExt a (X ⊗ ᘁY) k (𝟙_ C) n :=
  CatLib.Bar.toUnit a k X Y n

#print axioms IsProjectiveRelativeTo.tensorLeft
#print axioms IsProjectiveRelativeTo.tensorRight
#print axioms IsProjectiveRelativeTo.rightDual
#print axioms IsProjectiveRelativeTo.leftDual
#print axioms Augmented.transfer
#print axioms CatLib.Bar.rightAdjunction
#print axioms CatLib.Bar.leftAdjunction
#print axioms CatLib.Bar.toUnit
#print axioms CatLib.Bar.fromUnit
#print axioms AllowableExact.tensorQuotientFirst
#print axioms AllowableExact.tensorQuotient
#print axioms AllowableExact.finrank_tensor
#print axioms AllowableExact.finrank_unit
#print axioms AllowableExact.finrank_second_of_cover
#print axioms AllowableExact.post_anticommute
#print axioms ExtensionPath.run_tensor
#print axioms CatLib.Bar.graded_commutative
