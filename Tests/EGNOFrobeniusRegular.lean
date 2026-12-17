/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:28:34 +08:00
-/
import CatLib.TensorCategory.Module.FrobeniusRegular

open CategoryTheory MonoidalCategory MonObj CatLib FrobeniusPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A] [HasRightDual A]
    (φ : RightModules.dualRegular A ≅ RightModules.regular A)

example :
    letI := ofRegularIso A φ
    IsFrobeniusAlgebraObject A :=
  isFrobenius_ofRegularIso A φ

example :
    letI := ofRegularIso A φ
    ComonObj.comul (X := A) =
      (regularIso A φ).inv ≫ @rightAdjointMate C _ _ (A ⊗ A) A hasRightDualTensor _ μ[A] ≫
        ((regularIso A φ).hom ⊗ₘ (regularIso A φ).hom) :=
  ofRegularIso_comul A φ

example :
    letI := ofRegularIso A φ
    ComonObj.counit (X := A) = (regularIso A φ).inv ≫ (η[A])ᘁ :=
  ofRegularIso_counit A φ

#print axioms RightModules.dualRegular
#print axioms CatLib.FrobeniusPairing.counit_comul
#print axioms CatLib.FrobeniusPairing.comul_counit
#print axioms CatLib.FrobeniusPairing.comul_assoc
#print axioms CatLib.FrobeniusPairing.comonObj
#print axioms CatLib.FrobeniusPairing.isFrobenius
#print axioms CatLib.FrobeniusPairing.regularPairing_eval
#print axioms CatLib.FrobeniusPairing.ofRegularIso
#print axioms CatLib.FrobeniusPairing.isFrobenius_ofRegularIso
#print axioms CatLib.FrobeniusPairing.ofRegularIso_counit
#print axioms CatLib.FrobeniusPairing.ofRegularIso_comul
