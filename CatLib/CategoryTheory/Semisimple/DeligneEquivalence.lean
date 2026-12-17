/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:37:09 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence
public import CatLib.FusionCategory.Equivalence

/-! # Comparing a Deligne product to a split semisimple target

A separately right-exact bilinear functor extends to an equivalence when its
values on simple pairs represent all simple classes without repetition.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace CatLib.DeligneTensorProduct
universe u
variable {k I J : Type u} [Field k] [Finite I] [Finite J] {C D A P : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} A] [Category.{u} P]
  [Abelian C] [Abelian D] [Abelian A] [Abelian P] [Linear k C] [Linear k D] [Linear k A] [Linear k P]
  [LocallyFinite k C] [LocallyFinite k D]
  (T : DeligneTensorProduct.{u,u+1} k C D P) (H : RightExactBilinearFunctor k C D A)
  (c : I ≃ SimpleClass C) (d : J ≃ SimpleClass D)
  (sc : IsSplit k C) (sd : IsSplit k D) (sa : IsSplit k A)
  (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y) (ha : ∀ Z : A, IsFiniteSemisimple Z)
  (e : I × J ≃ SimpleClass A) (rep : ∀ i j, H.obj.obj ((c i).rep, (d j).rep) ≅ (e (i,j)).rep)
attribute [local instance] Abelian.hasFiniteBiproducts
include c d sc sd sa hc hd ha e rep

/-- The equivalence functor is the actual extension of the specified bifunctor. -/
theorem isEquivalence_lift_of_simplePairs : (T.lift H).obj.IsEquivalence := by
  let L := T.lift H
  let : L.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ L.property.1
  let : L.obj.Linear k := L.property.2
  let b := simpleEquiv c d sc sd hc hd T
  have map (i : SimpleClass P) : L.obj.obj i.rep ≅ ((b.symm.trans e) i).rep := by
    exact L.obj.mapIso (eqToIso (congrArg SimpleClass.rep (b.apply_symm_apply i).symm) ≪≫
      simpleEquivRepIso c d sc sd hc hd T (b.symm i)) ≪≫
      (T.liftIso H).app _ ≪≫ rep (b.symm i).1 (b.symm i).2
  let cmp := T.comparison (ofSplitSemisimple c d sc sd hc hd)
  let : cmp.functor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift _).property.1
  exact SimpleClass.isEquivalence_of_simpleEquiv L.obj (b.symm.trans e) map sa
    (isFiniteSemisimple_of_equivalence cmp (GradedVec.semisimple k)) ha

end CatLib.DeligneTensorProduct
