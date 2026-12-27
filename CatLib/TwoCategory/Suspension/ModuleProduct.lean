/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:35:09 +08:00
-/
module

public import CatLib.TwoCategory.Suspension.AlgebraProduct
public import CatLib.TwoCategory.Suspension.ExteriorLinearity
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-! # Objectwise relative Deligne tensor products in the suspension

The second right module acquires a left action by restriction along the
braided equivalence to the reversed tensor category. In algebra presentations
the product is the module category of the braided tensor of algebras.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.SemisimpleModuleCat

open CategoryTheory.Bicategory CategoryTheory.Bicategory.SeparableMonad MonoidalCategory MonoidalOpposite CatLib
open CatLib.LeftActionModules CatLib.TwoCategory.Suspension
open scoped CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe v u w vD uD
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {X Y : SemisimpleModuleCat.{v, max u v} k C}

/-- Forget a bicategorical equivalence down to its functors on carriers. -/
def underlyingEquivalence (e : Bicategory.Equivalence X Y) : X.carrier ≌ Y.carrier :=
  CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
      congrArg Subtype.val e.unit.inv_hom_id⟩
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
      congrArg Subtype.val e.counit.inv_hom_id⟩

/-- The same equivalence regarded as one of left modules over the reverse base. -/
def asRightEquivalence (e : Bicategory.Equivalence X Y) :
    ModuleEquivalence Cᴹᵒᵖ X.carrier Y.carrier where
  toModuleFunctor := ModuleFunctor.ofRightLinear C e.hom.functor
  isEquivalence := (underlyingEquivalence e).isEquivalence_functor

variable [BraidedCategory C]

/-- Restrict the equivalence along the braided reversal of the base. -/
def asLeftEquivalence (e : Bicategory.Equivalence X Y) :
    letI := leftFromRight C X.carrier
    letI := leftFromRight C Y.carrier
    ModuleEquivalence C X.carrier Y.carrier := by
  letI := leftFromRight C X.carrier
  letI := leftFromRight C Y.carrier
  exact { toModuleFunctor := RestrictAction.restrict (mopFunctor C) (asRightEquivalence e).toModuleFunctor
          isEquivalence := (underlyingEquivalence e).isEquivalence_functor }

/-- Relative pairings between finite semisimple right modules use the
induced left action on the second variable. -/
abbrev RelativeProduct (X Y Z : SemisimpleModuleCat.{v, max u v} k C) :=
  letI := AdmitsLocallyFinite.toAbelian k X.carrier
  letI := AdmitsLocallyFinite.toAbelian k Y.carrier
  letI := AdmitsLocallyFinite.toAbelian k Z.carrier
  letI := leftFromRight C Y.carrier
  RelativeDeligneTensorProduct.{vD,uD} (C := C) (M := X.carrier) (N := Y.carrier)
    (P := Z.carrier) k

/-- Fix a point of the first module category in a relative pairing. -/
abbrev RelativeProduct.second {Z : SemisimpleModuleCat.{v, max u v} k C}
    (T : RelativeProduct X Y Z) (x : X.carrier) : Y.carrier ⥤ Z.carrier :=
  letI := AdmitsLocallyFinite.toAbelian k X.carrier
  letI := AdmitsLocallyFinite.toAbelian k Y.carrier
  letI := AdmitsLocallyFinite.toAbelian k Z.carrier
  letI := leftFromRight C Y.carrier
  T.tensor.obj.second x

/-- The same product still represents balanced pairings after changing
both presentations of the input module categories. -/
def relativeOfEquivalences {X' Y' Z : SemisimpleModuleCat.{v, max u v} k C}
    (e : Bicategory.Equivalence X X') (f : Bicategory.Equivalence Y Y')
    (T : RelativeProduct X' Y' Z) : RelativeProduct X Y Z := by
  letI := AdmitsLocallyFinite.toAbelian k X.carrier
  letI := AdmitsLocallyFinite.toAbelian k Y.carrier
  letI := AdmitsLocallyFinite.toAbelian k X'.carrier
  letI := AdmitsLocallyFinite.toAbelian k Y'.carrier
  letI := AdmitsLocallyFinite.toAbelian k Z.carrier
  letI := leftFromRight C Y.carrier
  letI := leftFromRight C Y'.carrier
  letI : (asRightEquivalence e).toFunctor.Linear k := e.hom.isRightExactLinear.2.1
  letI : (asLeftEquivalence f).toFunctor.Linear k := f.hom.isRightExactLinear.2.1
  exact T.ofSourceEquivalence (asRightEquivalence e) (asLeftEquivalence f)

variable [AdmitsMultifusion k C]

/-- The relative product of algebra presentations is represented by
the product algebra in the completed delooping. -/
def relativeOfPresentations {P Q : SeparableMonad (MonoidalDelooping C)}
    (e : Bicategory.Equivalence X (leftModObj k P)) (f : Bicategory.Equivalence Y (leftModObj k Q)) :
    RelativeProduct X Y (leftModObj k (tensorPresentation P Q)) :=
  relativeOfEquivalences e f (relativeProduct P Q k)

/-- The second slice of a pairing from presentations is an ordinary
exterior product after the chosen equivalence on the second argument. -/
theorem relativeOfPresentations_second {P Q : SeparableMonad (MonoidalDelooping C)}
    (e : Bicategory.Equivalence X (leftModObj k P)) (f : Bicategory.Equivalence Y (leftModObj k Q))
    (x : X.carrier) :
    RelativeProduct.second (relativeOfPresentations e f) x =
      f.hom.functor ⋙ exteriorRight Q.algebra.X (e.hom.functor.obj x) := by
  let := AdmitsLocallyFinite.toAbelian k X.carrier
  let := AdmitsLocallyFinite.toAbelian k Y.carrier
  let := modAbelian k (tensorPresentation P Q).isSeparableAlgebra_algebra
  let := modAbelian k P.isSeparableAlgebra_algebra
  let := modAbelian k Q.isSeparableAlgebra_algebra
  let := leftFromRight C Y.carrier
  let := leftFromRight C (leftModObj k Q).carrier
  exact BalancedBifunctor.precompose_second (relativeProduct.{v,u,w,v,u} P Q k).tensor.obj
    (asRightEquivalence e).toFunctor (asLeftEquivalence f).toFunctor x

/-- Relative Deligne products stay in the bicategory of finite semisimple
modules over a braided multifusion category. -/
theorem exists_relativeProduct [IsAlgClosed k] [CharZero k]
    (X Y : SemisimpleModuleCat.{v, max u v} k C) :
    ∃ Z : SemisimpleModuleCat.{v, max u v} k C,
      ∃ T : RelativeProduct.{v,u,w,vD,uD} X Y Z,
        ∀ x, Nonempty ((RelativeProduct.second T x).RightLinear C) := by
  obtain ⟨P, ⟨e⟩⟩ := exists_leftModObj_equivalence k X
  obtain ⟨Q, ⟨f⟩⟩ := exists_leftModObj_equivalence k Y
  refine ⟨leftModObj k (tensorPresentation P Q),
    relativeOfPresentations (TwoCategory.reverse e) (TwoCategory.reverse f), fun x => ?_⟩
  rw [relativeOfPresentations_second]
  let : (exteriorRight Q.algebra.X ((TwoCategory.reverse e).hom.functor.obj x)).RightLinear C :=
    exteriorRightLinear Q.algebra.X _
  exact ⟨CategoryTheory.Functor.RightLinear.comp _ _⟩

end CategoryTheory.SemisimpleModuleCat
