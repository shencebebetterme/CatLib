/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:05 +08:00
-/
import CatLib.TwoCategory.Morita.Ordered.External

/-! Regression checks for ordered pseudofunctors and their higher morphisms. -/

namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (R : RightAction P X) (T : RightAction P Y)

example (x : X) (p : P) : R.external.act.obj (⟨x⟩,⟨p⟩) = ⟨R.act x p⟩ := rfl

example (F : R.Maps T) (x : X) :
    (R.mapEquiv T F).val.obj ⟨x⟩ = LocallyDiscrete.mk (F.val x) := rfl

example (F H : R.Maps T) (p : F ≤ H) (x : X) :
    ((RightAction.pseudonatEquiv F H p).app ⟨x⟩).as = homOfLE (p x) := rfl

example (F H : R.Equivariant T) (s t : Pseudofunctor.StrongTrans F.val H.val) :
    Nonempty (Pseudofunctor.StrongTrans.Modification s t) :=
  ⟨(RightAction.modificationUnique (F := F) (H := H) s t).default⟩

variable {a b : P} (S : Gray.Algebra (gray P) ⟨a⟩) (U : Gray.Algebra (gray P) ⟨b⟩)

example (x : Bimodule S U) (M : Module S) :
    ((wattsEquivariant S U).symm x).val.obj ⟨M⟩ = ⟨(tensorWith x).val M⟩ := rfl

example (x y : Bimodule S U)
    (t : Pseudofunctor.StrongTrans ((wattsEquivariant S U).symm x).val
      ((wattsEquivariant S U).symm y).val) : x ≤ y := (wattsPseudonat S U x y).symm t

#print axioms lift_lower
#print axioms strongTrans_ext
#print axioms RightAction.external
#print axioms RightAction.mapEquiv
#print axioms RightAction.mapEquiv_identity
#print axioms RightAction.mapEquiv_comp
#print axioms RightAction.pseudonatEquiv
#print axioms RightAction.app_action
#print axioms RightAction.modificationUnique
#print axioms wattsEquivariant
#print axioms wattsPseudonat

end CatLib.TwoCategory.Gray.Ordered
