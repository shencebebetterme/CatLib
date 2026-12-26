/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:46:58 +08:00
-/
import CatLib.FusionCategory.MugerBraidedDecomposition

noncomputable section
open CategoryTheory MonoidalCategory CatLib
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open scoped TensorProduct
universe u v w

section
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type w} [Category.{v} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
  (nd : IsMugerNondegenerate S.Category) (nz : FusionCategory.intrinsicDim k S.Category ≠ 0)

example : SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C :=
  S.multiplicationEquivOfNonzero nd nz

example (X X' : S.Category) (Y Y' : S.centralizer.Category) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (X.obj ⊗ Y.obj ⟶ X'.obj ⊗ Y'.obj),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = f.hom ⊗ₘ g.hom :=
  S.multiplication_homEquiv nd nz X X' Y Y'
end

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

local notation "T" => DeligneTensorProduct.ofMultifusion k S.Category S.centralizer.Category

example (r : RibbonStructure C) (h : (S.restrictRibbon r).IsModular k) :
    ((T).lift S.multiplicationBilinear).obj.IsEquivalence :=
  S.isEquivalence_multiplicationLift_of_modular T r h

#print axioms CatLib.ClosedSimpleClasses.multiplication_homEquiv
#print axioms CatLib.ClosedSimpleClasses.isEquivalence_multiplicationLift_of_modular
#check CatLib.ClosedSimpleClasses.mugerBraidedEquivalence
#check CatLib.ClosedSimpleClasses.mugerBraidedEquivalenceExterior
#print axioms CatLib.ClosedSimpleClasses.mugerBraidedEquivalence
#print axioms CatLib.ClosedSimpleClasses.mugerBraidedEquivalenceExterior

