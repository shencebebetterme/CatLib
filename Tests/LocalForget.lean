/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:26:59 +08:00
-/
import CatLib.TwoCategory.Local.Forget

/-! Clients for lifting functors from 2Vect to modules over a sum-of-units category. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib CatLib.TwoCategory
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction

namespace LocalForgetTests
attribute [local instance] Abelian.hasFiniteBiproducts
universe v u w t

variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
    [MultifusionCategory k C] (h : ∀ X : C, IsSumOfTensorUnits X)
    {M N : ModCat.{v,u} k C}

include h in
example {F G : M ⟶ N} (η : F.obj.toFunctor ⟶ G.obj.toFunctor) :
    IsModuleNatTrans C η :=
  ModCat.isModuleNatTrans_of_units (M := M) (N := N) h η

variable (sc : Function.Surjective (algebraMap k (End (𝟙_ C))))

example (F : M.toTwoVect ⟶ N.toTwoVect) :
    (ModCat.forget M N).obj (ModCat.liftOfUnits h sc F) = F := rfl

example (F : M.toTwoVect ⟶ N.toTwoVect) (X : C) (m : M) :
    μₗ (ModCat.liftOfUnits h sc F).obj.toFunctor X m =
      (ModCat.unitLineator (M := M) (N := N) h sc F.obj X m).hom := rfl

/-- Even for a pre-existing module functor, the lineator is the one
obtained by extending the unit component. -/
theorem lineator_unique (F : M ⟶ N) (X : C) (m : M) :
    μₗ F.obj.toFunctor X m =
      (ModCat.unitLineator (M := M) (N := N) h sc F.obj.toFunctor X m).hom := by
  let L := ModCat.liftOfUnits h sc ((ModCat.forget M N).obj F)
  have w := ModCat.isModuleNatTrans_of_units (M := M) (N := N)
    (F := F.obj.toFunctor) (G := L.obj.toFunctor) h (𝟙 F.obj.toFunctor)
  have eq : μₗ F.obj.toFunctor X m ≫ 𝟙 _ = X ⊴ₗ 𝟙 (F.obj.toFunctor.obj m) ≫
      μₗ L.obj.toFunctor X m := w X m
  erw [Category.comp_id, actionHomRight_id, Category.id_comp] at eq
  exact eq

variable [IsAlgClosed k] [Simple (𝟙_ C)]

/-- The equivalence is available in arbitrary universes. -/
def forgetEquivalence (M N : ModCat.{v,u} k C) :
    (M ⟶ N) ≌ (M.toTwoVect ⟶ N.toTwoVect) := by
  let := ModCat.forget_isEquivalence h M N
  exact (ModCat.forget M N).asEquivalence

end LocalForgetTests

#print axioms ModCat.map_ext_unit
#print axioms ModCat.extend_unit_iso
#print axioms ModCat.isModuleNatTrans_of_units
#print axioms ModCat.forget_full
#print axioms ModCat.unitLineator_assoc
#print axioms ModCat.leftLinearOfUnits
#print axioms ModCat.liftOfUnits
#print axioms ModCat.forget_isEquivalence_of_unit_scalars
#print axioms ModCat.forget_isEquivalence
#print axioms LocalForgetTests.lineator_unique
#print axioms LocalForgetTests.forgetEquivalence
