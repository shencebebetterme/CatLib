/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:02:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Collapse
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Transport of cochains to the low tensor powers

These identifications use no additive structure. The maps on automorphisms
are the restrictions of the endomorphism monoid maps to units.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
section
variable {P Q : Type*} [Category* P] [Category* Q] {U : Q ⥤ D} {V : P ⥤ D}
  (e : P ≌ Q) (p : e.functor ⋙ U ≅ V)

/-- Change of variables followed by conjugation. -/
def transportEnd : End U ≃* End V :=
  ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj e.functor)).mulEquivEnd U).trans p.conj

def transportAut : Aut U ≃* Aut V :=
  ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj e.functor)).autMulEquivOfFullyFaithful
      U).trans (Aut.autMulEquivOfIso p)

omit [MonoidalCategory D] in
theorem transportAut_toEnd (a : Aut U) :
    (transportAut e p a).toEnd = transportEnd e p a.toEnd := rfl

omit [MonoidalCategory D] in
@[reassoc] theorem transportEnd_app (a : End U) (X : P) :
    p.hom.app X ≫ (transportEnd e p a).asHom.app X =
      a.asHom.app (e.functor.obj X) ≫ p.hom.app X := by
  change p.hom.app X ≫ p.inv.app X ≫ _ = _
  rw [Iso.hom_inv_id_app_assoc]
  rfl

omit [MonoidalCategory D] in
theorem transportEnd_eq (a : End U) (b : End V) :
    b = transportEnd e p a ↔ ∀ X, p.hom.app X ≫ b.asHom.app X =
      a.asHom.app (e.functor.obj X) ≫ p.hom.app X := by
  constructor
  · rintro rfl
    exact transportEnd_app e p a
  · intro h
    apply End.ext
    apply NatTrans.ext
    funext X
    apply (cancel_epi (p.hom.app X)).mp
    rw [h, transportEnd_app]

end

variable (F : C ⥤ D) [F.Monoidal]

abbrev oneEnd : End (F) ≃* Cochains F (Fin 2) :=
  transportEnd (unary C) (oneIso F)

abbrev oneAut : Aut (F) ≃* Automorphisms F 1 :=
  transportAut (unary C) (oneIso F)

abbrev twoEnd : End (two (ofMonoidal D) F) ≃* Cochains F (Fin 3) :=
  transportEnd (binary C) (twoIso F)

abbrev twoAut : Aut (two (ofMonoidal D) F) ≃* Automorphisms F 2 :=
  transportAut (binary C) (twoIso F)

abbrev threeEnd : End (three (ofMonoidal D) F) ≃* Cochains F (Fin 4) :=
  transportEnd (ternary C) (threeIso F)

abbrev threeAut : Aut (three (ofMonoidal D) F) ≃* Automorphisms F 3 :=
  transportAut (ternary C) (threeIso F)

abbrev fourEnd : End (four (ofMonoidal D) F) ≃* Cochains F (Fin 5) :=
  transportEnd (quaternary C) (fourIso F)

abbrev fourAut : Aut (four (ofMonoidal D) F) ≃* Automorphisms F 4 :=
  transportAut (quaternary C) (fourIso F)

end Low

end CatLib.TensorNerve
