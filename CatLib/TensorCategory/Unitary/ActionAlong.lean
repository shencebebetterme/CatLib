/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:12:01 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationTransport
public import CatLib.TensorCategory.Unitary.ActionReflection

/-! # Pulling a dagger action back along an equivalence

For the transported action, the lineator is the inverse counit of the
equivalence. A dagger-preserving forward functor and a unitary counit
therefore suffice for the transported action to be a dagger action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib.Unitary
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (C : Type*) [Category* C] [MonoidalCategory C] {M N : Type*}
  [Category* M] [Category* N] [MonoidalLeftAction C N] (e : M ≌ N)

/-- The forward lineator for the transported action is the inverse counit. -/
theorem LinearAction.along_lineator (X : C) (m : M) :
    letI := LinearAction.along C e
    letI := LinearAction.alongLinear C e
    Functor.LeftLinear.μₗIso e.functor X m = (LinearAction.alongIso C e X m).symm := by
  let := LinearAction.along C e
  let := LinearAction.alongLinear C e
  apply Iso.ext
  change e.counitIso.inv.app (X ⊙ₗ e.functor.obj m) ≫
    e.functor.map (𝟙 _) = e.counitIso.inv.app _
  rw [e.functor.map_id]
  exact Category.comp_id _

/-- Transport of a dagger action needs only the forward dagger functor
and unitarity of the counit. -/
theorem Unitary.Modules.DaggerAction.along [DaggerCategory C] [DaggerCategory M]
    [DaggerCategory N] [Modules.DaggerAction C N]
    (h : PreservesDagger e.functor) (u : ∀ n, IsUnitaryIso (e.counitIso.app n)) :
    letI := LinearAction.along C e
    Modules.DaggerAction C M := by
  let := LinearAction.along C e
  let := LinearAction.alongLinear C e
  apply Modules.DaggerAction.of_faithful (C := C) h
  intro X m
  rw [LinearAction.along_lineator]
  exact (u _).symm

end CatLib
