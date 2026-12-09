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

/-- Underlying functor after undoing the reversal of both tensor products. -/
def unreversedFunctor (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) : C ⥤ D := mopFunctor C ⋙ F ⋙ unmopFunctor D

instance (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.IsEquivalence] : (unreversedFunctor F).IsEquivalence := by
  unfold unreversedFunctor
  let : (mopFunctor C).IsEquivalence := inferInstanceAs (mopEquiv C).functor.IsEquivalence
  let : (unmopFunctor D).IsEquivalence := inferInstanceAs (unmopEquiv D).functor.IsEquivalence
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

end CatLib
