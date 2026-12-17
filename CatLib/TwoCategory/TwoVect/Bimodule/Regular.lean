/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:00 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Bimodule.Basic

/-! # The regular bimodule of an algebra in 2Vect

Left and right multiplication are both given by the actual Deligne
multiplication 1-cell. The two equivalences between actions and monoidal
functors identify the resulting actions with the regular ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace Coherence
variable {D : Type*} [Category* D] {m : D × D ⥤ D} {e : D} (t : Coherence m e)

/-- Left multiplication gives a strong monoidal functor with reversed
composition of endofunctors. -/
@[instance_reducible] def leftTranslations :
    letI := t.monoidal
    (Functor.curry.obj m ⋙ mopFunctor _).Monoidal :=
  letI := t.monoidal
  MonoidalLeftAction.curriedActionMopMonoidal D D

/-- Right multiplication is monoidal for diagrammatic composition. -/
@[instance_reducible] def rightTranslations :
    letI := t.monoidal
    (Functor.curry.obj m).flip.Monoidal :=
  letI := t.monoidal
  MonoidalRightAction.curriedActionMonoidal

theorem leftTranslations_action :
    letI := t.monoidal
    letI := t.leftTranslations
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (Functor.curry.obj m ⋙ mopFunctor _) = (inferInstance : MonoidalLeftAction D D) :=
  letI := t.monoidal
  (monoidalLeftActionEquiv D D).left_inv inferInstance

theorem rightTranslations_action :
    letI := t.monoidal
    letI := t.rightTranslations
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (Functor.curry.obj m).flip = (inferInstance : MonoidalRightAction D D) :=
  letI := t.monoidal
  (monoidalRightActionEquiv D D).left_inv inferInstance

end Coherence

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A : TwoVect.{u,u+1} k}

namespace Algebra
variable (R : Algebra A)

/-- Multiplication as the regular left module. -/
def regularLeft : letI := R.monoidal; InternalModule A :=
  letI := R.monoidal
  { space := A, act := R.mul
    coherence := R.coherence.leftTranslations }

/-- Multiplication as the regular right module. -/
def regularRight : letI := R.monoidal; InternalRightAction A A :=
  letI := R.monoidal
  { act := R.mul
    coherence := R.coherence.rightTranslations }

theorem regularLeft_action :
    letI := R.monoidal
    R.regularLeft.action = (inferInstance : MonoidalLeftAction A.carrier A.carrier) :=
  R.coherence.leftTranslations_action

theorem regularRight_action :
    letI := R.monoidal
    R.regularRight.action = (inferInstance : MonoidalRightAction A.carrier A.carrier) :=
  R.coherence.rightTranslations_action

/-- Transport the regular interchange along equalities of actions. -/
@[instance_reducible] def regularInterchange {D : Type*} [Category* D] [MonoidalCategory D]
    {L : MonoidalLeftAction D D} {S : MonoidalRightAction D D}
    (hL : L = selfLeftAction D)
    (hS : S = selfRightAction D) :
    @BimoduleCategory D D D _ _ _ _ _ L S := by
  subst L S
  exact BimoduleCategory.regular

/-- Multiplication on both sides and the inverse associator form the
regular bimodule of `R`. -/
def regularBimodule : letI := R.monoidal; InternalBimodule A A := by
  letI := R.monoidal
  exact ⟨R.regularLeft, R.regularRight,
    regularInterchange (D := A.carrier) R.regularLeft_action R.regularRight_action⟩

end Algebra

end CatLib.TwoCategory.TwoVect
