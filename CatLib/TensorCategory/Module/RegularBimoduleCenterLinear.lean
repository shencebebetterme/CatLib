/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:57:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularBimoduleCenter
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear
public import CatLib.TensorCategory.Module.RegularActionLinear
public import CatLib.FusionCategory.Center.Linear
public import CatLib.CategoryTheory.Abelian.Subquotients

/-! # Linearity and the forgetful functor in the regular bimodule equivalence

No exactness assumptions are necessary for the identity of subquotient images.
On an additive monoidal category the regular bimodule equivalence is additive,
and over linear categories it is linear over the same scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor

open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [MonoidalCategory C]
local notation "B" => BimoduleFunctor C C C C

/-- Dominance of the forgetful functor is equivalently dominance of evaluation
at the unit on bimodule endofunctors, the reduction in Corollary 7.13.11. -/
theorem dominant_forget_iff_evaluateUnit :
    IsDominant (Center.forget C) ↔ IsDominant (evaluateUnit C) := by
  constructor
  · intro h Y
    obtain ⟨Z, S, i, p, hi, hp⟩ := h Y
    exact ⟨(regularCenter C).obj Z, S, i ≫ (regularCenterForgetIso C).inv.app Z, p,
      inferInstance, hp⟩
  · intro h Y
    obtain ⟨T, S, i, p, hi, hp⟩ := h Y
    let Z := (regularCenter C).objPreimage T
    let e := (evaluateUnit C).mapIso ((regularCenter C).objObjPreimageIso T).symm ≪≫
      (regularCenterForgetIso C).app Z
    exact ⟨Z, S, i ≫ e.hom, p, inferInstance, hp⟩

/-- Forgetting both actions identifies an arbitrary regular bimodule endofunctor
with tensoring on the right by its value on the unit. -/
def regularFunctorIso (T : B) : tensorRight (T.toFunctor.obj (𝟙_ C)) ≅ T.toFunctor :=
  ModuleFunctor.forget.mapIso (ModuleFunctor.regularComparison T.toModuleFunctor)

variable [Preadditive C] [MonoidalPreadditive C]

instance regularRight_additive (X : C) :
    (MonoidalRightAction.actionRight C X).Additive :=
  inferInstanceAs (tensorRight X).Additive

instance regularFunctor_additive (T : B) : T.toFunctor.Additive :=
  Functor.additive_of_iso (regularFunctorIso C T)

instance regularCenter_additive : (regularCenter C).Additive where
  map_add {Z W f g} := by
    apply Quiver.Hom.unmop_inj
    apply Hom.ext
    ext X
    exact (tensorLeft X).map_add (f := f.f) (g := g.f)

instance regularCenterEquivalence_additive : (regularCenterEquivalence C).functor.Additive :=
  regularCenter_additive C

instance evaluateUnit_additive : (evaluateUnit C).Additive where map_add := by intros; rfl

instance regularEnd_preadditive : MonoidalPreadditive B where
  whiskerLeft_zero := Hom.ext rfl
  zero_whiskerRight {X Y Z} := by
    apply Hom.ext
    ext m
    exact X.toFunctor.map_zero _ _
  whiskerLeft_add _ _ := Hom.ext rfl
  add_whiskerRight {X Y Z} f g := by
    apply Hom.ext
    ext m
    exact X.toFunctor.map_add (f := f.hom.app m) (g := g.hom.app m)

variable (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance regularRight_linear (X : C) :
    (MonoidalRightAction.actionRight C X).Linear k :=
  inferInstanceAs ((tensorRight X).Linear k)

instance regularFunctor_linear (T : B) : T.toFunctor.Linear k :=
  Functor.linear_of_iso k (regularFunctorIso C T)

instance regularCenter_linear : (regularCenter C).Linear k where
  map_smul {Z W} f r := by
    apply Quiver.Hom.unmop_inj
    apply Hom.ext
    ext X
    exact (tensorLeft X).map_smul r f.f

instance regularCenterEquivalence_linear : (regularCenterEquivalence C).functor.Linear k :=
  regularCenter_linear C k

instance evaluateUnit_linear : (evaluateUnit C).Linear k where map_smul := by intros; rfl

instance regularEnd_linear : MonoidalLinear k B where
  whiskerLeft_smul _ _ _ _ _ := Hom.ext rfl
  smul_whiskerRight r _ _ f X := by
    apply Hom.ext
    ext m
    exact X.toFunctor.map_smul r (f.hom.app m)

end CatLib.BimoduleFunctor
