/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:45:10 +08:00
-/
import CatLib.FusionCategory.Center.FactorizableCriterion

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
universe u
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts pairSourceBraiding
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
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

example : ((T).lift (pairBilinear k)).obj = centerLift k C T := rfl

example : IsFactorizable k C T ↔ IsMugerNondegenerate C := isFactorizable_iff_muger k C T

example (r : RibbonStructure C) (hm : r.IsModular k) : (centerLift k C T).IsEquivalence :=
  isEquivalence_pairLift_of_modular k T r hm

example (r : RibbonStructure C) (hm : r.IsModular k) :
    TensorCategory.IsDeligneProduct k (pairFunctor C) :=
  pairFunctor_isDeligneProduct k r hm

open scoped TensorProduct in
example (r : RibbonStructure C) (hm : r.IsModular k) (X X' Y Y' : C) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y' ⟶ Y)) ≃ₗ[k]
        ((pairFunctor C).obj (X,Yᘁ) ⟶ (pairFunctor C).obj (X',Y'ᘁ)),
      ∀ (f : X ⟶ X') (g : Y' ⟶ Y), e (f ⊗ₜ[k] g) = (pairFunctor C).map (Prod.mkHom f (gᘁ)) :=
  pairFunctor_dual_homEquiv k r hm X X' Y Y'

#print axioms CatLib.FusionCenter.pairFunctor_isDeligneProduct
#print axioms CatLib.FusionCenter.pairFunctor_isDeligneProduct_op
#print axioms CatLib.FusionCenter.pairFunctor_homEquiv
#print axioms CatLib.FusionCenter.pairFunctor_dual_homEquiv
#print axioms CatLib.FusionCenter.isEquivalence_pairLift_of_modular
#print axioms CatLib.FusionCenter.braidedDeligneFactorization
#print axioms CatLib.FusionCenter.factorizationExteriorBraided
