/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:58:49 +08:00
-/
import CatLib.TwoCategory.Morita.Ordered.Center.Gray

/-! # Client checks for the braided Morita equivalence in the ordered model -/

noncomputable section
open CategoryTheory
open CatLib.TwoCategory.Gray CatLib.TwoCategory.Gray.Ordered
open CatLib.TwoCategory.Gray.Ordered.Alg

variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T : Alg P} (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

example (Z : Center (EndMonoidal S)) (u : S ⟶ S) :
    ((regularCenter S).functor.obj Z).val u = u ≫ Z.1 := regularCenter_apply _ _

example (F : S.regularEnd) (u : T ⟶ T) :
    (transportRegular x y hx hy F).val u = conjugate x y (F.val (conjugate y x u)) :=
  transportRegular_apply _ _ _ _ _ _

example (Z : Center (EndMonoidal S)) :
    ((centerEquivalence x y hx hy).functor.obj Z).1.val = x.val * Z.1.val * y.val :=
  centerEquivalence_val _ _ _ _ _

example (Z : Center (EndMonoidal S)) (W : Center (EndMonoidal T)) :
    (centerEquivalence x y hx hy).functor.obj Z = W ↔ x ≫ W.1 = Z.1 ≫ x :=
  centerEquivalence_obj_eq_iff _ _ _ _ _ _

example : (regularCenter S).functor.Braided := inferInstance
example : (centerEquivalence x y hx hy).functor.Braided := inferInstance
example : (centerEquivalence x y hx hy).inverse.Braided := inferInstance
example : (centerEquivalence x y hx hy).unit.IsMonoidal := inferInstance
example : (centerEquivalence x y hx hy).counit.IsMonoidal := inferInstance

example (e : Bicategory.Equivalence (modOf S) (modOf T)) :
    (centerOfModuleEquivalence e).functor.Braided := inferInstance

example : Thin.StrictBraided (centerBiequivalence x y hx hy).functor
    S.centerBraiding T.centerBraiding :=
  centerBiequivalence_braided _ _ _ _

attribute [local instance] orderedThin

example (X Y : LocallyDiscrete S.cornerCenter) :
    let F := (centerBiequivalence x y hx hy).functor
    HEq (F.map₂Iso (S.centerSymmetry.contraction.cell X Y))
      (T.centerSymmetry.contraction.cell (F.obj X) (F.obj Y)) :=
  (centerBiequivalence_braided x y hx hy).contraction _ _ X Y

#print axioms regularOrderIso
#print axioms regularCenter_braided
#print axioms drinfeldEquivalence_braided
#print axioms transportCenter_comp
#print axioms transportRegular_apply
#print axioms centerEquivalence_obj_eq_iff
#print axioms centerEquivalence_braided
#print axioms centerEquivalence_inverse_braided
#print axioms centerEquivalence_unit_monoidal
#print axioms centerEquivalence_counit_monoidal
#print axioms regularCenter_naturality
#print axioms centerOfModuleEquivalence_braided
#print axioms centerBiequivalence_braided
#print axioms centerBiequivalence_inverse
#print axioms regularBiequivalence_braided
#print axioms Thin.StrictBraided.slide
#print axioms Thin.StrictBraided.hexagonR
#print axioms Thin.StrictBraided.hexagonS
#print axioms Thin.StrictBraided.contraction
