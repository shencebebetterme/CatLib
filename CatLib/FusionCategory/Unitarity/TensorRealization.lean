/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:23:41 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Conjugate
public import CatLib.TensorCategory.Module.ActionLineator
public import CatLib.TensorCategory.Unitary.ActionReflection
public import CatLib.TensorCategory.Unitary.Replacement
public import CatLib.TensorCategory.Unitary.RestrictionCriterion
public import CatLib.TensorCategory.Unitary.RightNormalization

/-! # Recovering a unitary tensor functor from a right regular realization

Conjugate the functor by the left corrections and change the restricted
source action along the resulting monoidal isomorphism. The new left
lineators are unitary, so the regular action detects unitarity.
-/

@[expose] public section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Functor.LeftLinear
open TensorCategory Modules
attribute [local instance] monoidalOppositeLeftAction DaggerCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096

variable {C D N : Type*} [Category* C] [Category* D] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D] [DaggerCategory C] [DaggerCategory D]
    [UnitaryMonoidalCategory D]
    [Preadditive N] [Linear ℂ N] [CStarCategory N]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
    [DaggerAction C N] [DaggerAction Dᴹᵒᵖ N]

/-- A fully faithful realization with unitary right lineators suffices.
The tensor functor itself need not be full or faithful. -/
theorem of_right_realization (F : C ⥤ D) [F.Monoidal] (u : UnitaryInterchange C D N) :
    letI := RestrictAction.action F D
    letI := RestrictAction.bimodule F D D
    ∀ (H : BimoduleFunctor C D D N) [H.toFunctor.Full] [H.toFunctor.Faithful],
      PreservesDagger H.toFunctor →
      (∀ (Y : Dᴹᵒᵖ) (m : D), IsUnitaryIso (μₗIso H.toFunctor Y m)) →
      IsUnitarizable F := by
  let := RestrictAction.action F D
  let := RestrictAction.bimodule F D D
  intro H _ _ h r
  obtain ⟨w,b⟩ := exists_left_correction F u H h r
  let G := conjFunctor F w
  let i := conjFunctorIso F w
  let L := RestrictAction.changeSource i H.toModuleFunctor
  refine isUnitarizable_iff.mpr ⟨G,_,i,inferInstance,?_⟩
  apply (DaggerAction.restrict_regular_iff G).mp
  have hf : H.toFunctor.Faithful := inferInstance
  let := RestrictAction.action G D
  let : L.toFunctor.Faithful := hf
  apply DaggerAction.of_faithful (F := L.toFunctor) h
  intro X m
  have eq : μₗIso L.toFunctor X m =
      (letI := RestrictAction.action F D
       μₗIso H.toFunctor X m ≪≫ H.toFunctor.mapIso (whiskerRightIso (w X) m)) :=
    Iso.ext rfl
  rw [eq]
  exact b X m

end CatLib.Unitary
