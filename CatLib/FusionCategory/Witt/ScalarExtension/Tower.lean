/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:40:11 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Embedding

/-! # Transitivity of change of field for the Witt group -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.ChangeField
open CategoryTheory MonoidalCategory DeligneTensorProduct ScalarExtension
open scoped Classical ScalarExtension TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} (L : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]

attribute [local instance] extended ScalarExtension.linear
open TensorProduct.AlgebraTensorModule
variable (M : Type) [Field M] [CharZero M] [IsAlgClosed M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M] (X : Model K)

def iterated : Realizes K M
    (ScalarExtension.of K L X.C ⋙ ScalarExtension.of L M (ScalarExtension K L X.C)) where
  hom U V := (cancelBaseChange K L M M (U ⟶ V)).symm
  map _ := rfl

def tower : LinearBraidedEquivalence M (model M X).C (model M (model L X)).C := by
  let := extended M (model L X)
  exact comparison M (B:=(model M X).C) (C:=(model M (model L X)).C) (iterated L M X).lift

theorem trans (x : WittGroup K) :
    embedding M (embedding L x) = embedding M x := by
  obtain ⟨Y,_,rfl⟩ := exists_anisotropic x
  rw [embedding_class,embedding_class,embedding_class]
  exact (of_equivalence (X:=model M Y) (Y:=model M (model L Y)) (tower L M Y)).symm

end CatLib.Witt.ChangeField
