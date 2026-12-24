/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:17:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Quotient
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-! # Descent of monoidal actions through congruences

A monoidal category acts on a quotient of its module category whenever
each action functor respects the defining relation. The original
associativity and unit isomorphisms descend component by component.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable (A : Type*) [Category* A] [MonoidalCategory A]
    {C : Type*} [Category* C] [MonoidalLeftAction A C] (r : HomRel C)

/-- The action of each object preserves the relation on arrows. -/
class ActionStable : Prop where
  map : ∀ (a : A) ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → r (a ⊴ₗ f) (a ⊴ₗ g)

namespace ActionStable
variable [Congruence r] [ActionStable A r]
local notation "Q" => CategoryTheory.Quotient r
local notation "P" => CategoryTheory.Quotient.functor r

/-- The given action on representatives of morphism classes. -/
@[instance_reducible] def actionStruct : MonoidalLeftActionStruct A Q where
  actionObj a X := (P).obj (a ⊙ₗ X.as)
  actionHomLeft f X := (P).map (f ⊵ₗ X.as)
  actionHomRight a {_ _} f := Quot.liftOn f (fun b => (P).map (a ⊴ₗ b)) (by
    intro f g h
    rw [HomRel.compClosure_iff_self] at h
    exact CategoryTheory.Quotient.sound _ (ActionStable.map a h))
  actionAssocIso a b X := (P).mapIso (αₗ a b X.as)
  actionUnitIso X := (P).mapIso (λₗ[A] X.as)

attribute [local instance] actionStruct

/-- The original unit, associativity and naturality laws pass to classes. -/
@[instance_reducible] def quotientAction : MonoidalLeftAction A Q where
  actionHom_def := by intros; rfl
  actionHomRight_id a X := congrArg (P).map (actionHomRight_id a X.as)
  id_actionHomLeft a X := congrArg (P).map (id_actionHomLeft a X.as)
  actionHom_comp := by
    rintro _ _ _ _ _ _ f g ⟨h⟩ ⟨i⟩
    have e := actionHom_comp f g h i
    simp only [actionHom_def] at e
    exact congrArg (P).map e
  actionAssocIso_hom_naturality := by
    rintro _ _ _ _ _ _ f g ⟨h⟩
    have e := actionAssocIso_hom_naturality f g h
    simp only [actionHom_def] at e
    exact congrArg (P).map e
  actionUnitIso_hom_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (P).map (actionUnitIso_hom_naturality (C := A) f)
  whiskerLeft_actionHomLeft a {_ _} f X := congrArg (P).map (whiskerLeft_actionHomLeft a f X.as)
  whiskerRight_actionHomLeft a f X := congrArg (P).map (whiskerRight_actionHomLeft a f X.as)
  associator_actionHom a b c X := congrArg (P).map (associator_actionHom a b c X.as)
  leftUnitor_actionHom a X := congrArg (P).map (leftUnitor_actionHom a X.as)
  rightUnitor_actionHom a X := congrArg (P).map (rightUnitor_actionHom a X.as)

end ActionStable
end CatLib
