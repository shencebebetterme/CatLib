/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:28:10 +08:00
-/
module

public import CatLib.FusionCategory.DrinfeldDimension
public import CatLib.FusionCategory.Symmetric.PowerTrace

/-! # Drinfeld and symmetric dimensions

With the identity twist, the quantum trace for the associated pivot is the
trace of the Drinfeld isomorphism.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

theorem symmetricDimension_eq_drinfeldDimension (X : C) :
    symmetricDimension k X = drinfeldDimension k X := by
  change quantumDimension k (𝟙 X ≫ (drinfeldIso X).hom) = _
  exact congrArg (quantumDimension k) (Category.id_comp (drinfeldIso X).hom)

end CatLib
