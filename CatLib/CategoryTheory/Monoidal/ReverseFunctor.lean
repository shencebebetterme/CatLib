/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:06:29 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-! # Simultaneously reversing the source and target tensor products

A monoidal functor between reverse tensor categories gives a monoidal functor
between the original categories, with tensorator at `(X,Y)` given by the
original tensorator at `(Y,X)`.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D]

instance (B : Type*) [Category* B] : (mopFunctor B).IsEquivalence :=
  inferInstanceAs (mopEquiv B).functor.IsEquivalence

instance (B : Type*) [Category* B] : (unmopFunctor B).IsEquivalence :=
  inferInstanceAs (unmopEquiv B).functor.IsEquivalence

/-- Underlying functor after undoing the reversal of both tensor products. -/
def unreversedFunctor (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) : C ⥤ D := mopFunctor C ⋙ F ⋙ unmopFunctor D

instance (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.IsEquivalence] : (unreversedFunctor F).IsEquivalence := by
  unfold unreversedFunctor
  infer_instance

variable [MonoidalCategory C] [MonoidalCategory D] (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.Monoidal]

instance : (unreversedFunctor F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (Functor.Monoidal.εIso F).unmop
  μIso X Y := (Functor.Monoidal.μIso F (mop Y) (mop X)).unmop
  μIso_hom_natural_left := fun f Y => congrArg Quiver.Hom.unmop (μ_natural_right F (mop Y) f.mop)
  μIso_hom_natural_right := fun X g => congrArg Quiver.Hom.unmop (μ_natural_left F g.mop (mop X))
  associativity := fun X Y Z => congrArg Quiver.Hom.unmop (associativity_inv F (mop Z) (mop Y) (mop X))
  left_unitality := fun X => congrArg Quiver.Hom.unmop (right_unitality F (mop X))
  right_unitality := fun X => congrArg Quiver.Hom.unmop (left_unitality F (mop X)) }

section Reverse
variable {C D : Type*} [Category* C] [Category* D]

/-- Reverse source and target together by `X^rev ↦ F(X)^rev`. -/
def reversedFunctor (F : C ⥤ D) : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ := unmopFunctor C ⋙ F ⋙ mopFunctor D

/-- Simultaneous reversal of a categorical equivalence. -/
def reversedEquivalence (e : C ≌ D) : Cᴹᵒᵖ ≌ Dᴹᵒᵖ :=
  (unmopEquiv C).trans (e.trans (mopEquiv D))

instance (F : C ⥤ D) [F.Full] : (reversedFunctor F).Full := by
  unfold reversedFunctor
  infer_instance

instance (F : C ⥤ D) [F.Faithful] : (reversedFunctor F).Faithful := by
  unfold reversedFunctor
  infer_instance

instance (F : C ⥤ D) [F.IsEquivalence] : (reversedFunctor F).IsEquivalence :=
  inferInstanceAs (reversedEquivalence F.asEquivalence).functor.IsEquivalence

variable [MonoidalCategory C] [MonoidalCategory D] (G : C ⥤ D) [G.Monoidal]

instance : (reversedFunctor G).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (Functor.Monoidal.εIso G).mop
  μIso X Y := (Functor.Monoidal.μIso G Y.unmop X.unmop).mop
  μIso_hom_natural_left := fun f Y => congrArg Quiver.Hom.mop (μ_natural_right G Y.unmop f.unmop)
  μIso_hom_natural_right := fun X g => congrArg Quiver.Hom.mop (μ_natural_left G g.unmop X.unmop)
  associativity := fun X Y Z => congrArg Quiver.Hom.mop (associativity_inv G Z.unmop Y.unmop X.unmop)
  left_unitality := fun X => congrArg Quiver.Hom.mop (right_unitality G X.unmop)
  right_unitality := fun X => congrArg Quiver.Hom.mop (left_unitality G X.unmop) }

instance (e : C ≌ D) [e.functor.Monoidal] : (reversedEquivalence e).functor.Monoidal :=
  inferInstanceAs (reversedFunctor e.functor).Monoidal
end Reverse

end CatLib
