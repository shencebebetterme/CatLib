/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:08:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteEndofunctor
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Detecting two-sided rigidity by a functor to a rigid category

The double dual permutes simple objects because it preserves the
length of the underlying object. No assumption on the endomorphisms
of the tensor unit or the splitting field is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section
variable {C D : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Category* D] [MonoidalCategory D] [RightRigidCategory D] (U : C ⥤ D) [U.Monoidal]

def doubleDualComparison (X : C) :
    U.obj ((doubleDual C).obj X) ≅ (doubleDual D).obj (U.obj X) :=
  let i := rightDualIso (mapExactPairing U X (Xᘁ))
    (RightRigidCategory.rightDual (U.obj X)).exact
  let := mapExactPairing U (Xᘁ) ((Xᘁ : C)ᘁ)
  rightDualIso (exactPairingCongrLeft (Y := U.obj ((Xᘁ : C)ᘁ)) i.symm)
    (RightRigidCategory.rightDual _).exact

theorem doubleDual_autoequivalence (V : Type*) [Category* V] [MonoidalCategory V]
    [RigidCategory V] : (doubleDual V).IsEquivalence := by
  have u (X : V) : ((ᘁX : V)ᘁ : V) ≅ X :=
    rightDualIso (RightRigidCategory.rightDual (ᘁX : V)).exact (LeftRigidCategory.leftDual X).exact
  let : (doubleDual V).EssSurj := ⟨fun X =>
    ⟨ᘁ(ᘁX : V),⟨(dualIso (u (ᘁX : V))).symm ≪≫ u X⟩⟩⟩
  exact {}

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [FiniteAbelianCategory k C] [RightRigidCategory C]
    {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [RigidCategory D]
    (U : C ⥤ D) [U.Monoidal] [U.ReflectsIsomorphisms] [U.PreservesEpimorphisms]
    (fin : ∀ X : D, HasFiniteLength X)

include k U fin in
theorem doubleDual_of_conservative : (doubleDual C).IsEquivalence := by
  let := doubleDual_preservesFiniteColimits k C
  let := doubleDual_autoequivalence D
  exact FiniteEndofunctor.of_comparison k (doubleDual C) U fin (doubleDual D)
    fun X => ⟨doubleDualComparison U X⟩

@[instance_reducible] def leftRigidOfConservative : LeftRigidCategory C :=
  have := doubleDual_of_conservative k U fin
  leftRigidCategoryOfDoubleDualEssSurj C

end CatLib
