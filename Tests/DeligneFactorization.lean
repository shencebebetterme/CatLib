/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:45:10 +08:00
-/
import CatLib.FusionCategory.Center.DeligneFactorization

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
universe u
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts pairSourceBraiding
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] (nd : IsMugerNondegenerate C)

local notation "T" => DeligneTensorProduct.ofMultifusion k C C

example : FactorizationProduct k T nd ≌ Center C := braidedDeligneFactorization k T nd

example : (braidedDeligneFactorization k T nd).functor.Braided := inferInstance
example : (braidedDeligneFactorization k T nd).inverse.Braided := inferInstance
example : (factorizationExterior k T nd).Braided := factorizationExteriorBraided k T nd

example (X Y : C) :
    (braidedDeligneFactorization k T nd).functor.obj ((factorizationExterior k T nd).obj (X,Y)) ≅
      (Center.ofBraided C).obj X ⊗ reverseBraided.obj Y :=
  (deligneFactorizationIso k T nd).app (X,Y)

#print axioms CatLib.FusionCenter.braidedDeligneFactorization
#print axioms CatLib.FusionCenter.factorizationExteriorBraided
