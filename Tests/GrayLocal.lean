/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:51:49 +08:00
-/
import CatLib.TwoCategory.Local.Gray.Composition
import CatLib.TwoCategory.Local.Gray.Thin
import CatLib.TwoCategory.Local.Gray.UnitAction

/-! Checks on the Gray module structures and the two locality pastings. -/

namespace CatLib.TwoCategory.Gray.Tests
open CategoryTheory Bicategory CatLib.TwoCategory.Gray.Algebra Algebra.RightModule

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {A X Y Z : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}
    {M : S.RightModule X} {N : S.RightModule Y} {P : S.RightModule Z}
    (h : M.Holonomy k) (t : N.Holonomy k) (r : P.Holonomy k)

example : S.regularRight.act = S.mul := rfl

example : S.regularRight.assoc = S.assoc := rfl

example : b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act ≅ M.act := h.hol

example (F H : M.Map N) (η : F ⟶ H) :
    M.act ◁ η.cell ≫ H.act.hom = F.act.hom ≫ (G.tensoringRight A).map₂ η.cell ▷ N.act := η.comm

example (F H : M.Map N) (η : F ⟶ H) :
    (Holonomy.source M N b).map η ≫ (Holonomy.viaSource (N := N) h).hom.app H =
      (Holonomy.viaSource (N := N) h).hom.app F ≫ (Holonomy.target M N).map η :=
  (Holonomy.viaSource (N := N) h).hom.naturality η

example (F H : h.Map t) (η : F.obj ⟶ H.obj) : F ⟶ H := h.fullyFaithful t |>.preimage η

example : (h.forget t).Full := inferInstance

example : (h.forget t).Faithful := inferInstance

example : h.id.obj.hom = 𝟙 X := rfl

example (j : M.Holonomy k) : h.Compatible j M.id ↔ h = j := h.compatible_id_iff j

example (F : h.Map t) (H : t.Map r) :
    Holonomy.compAround F.obj H.obj b ≪≫ whiskerRightIso h.hol (F.obj.hom ≫ H.obj.hom) =
      whiskerLeftIso (G.R (F.obj.hom ≫ H.obj.hom) A) r.hol ≪≫ F.obj.compSquare H.obj :=
  Holonomy.compatible_comp h t r F.obj H.obj F.property H.property

example (n : b.UnitNormalized) : (unitRightModule G X).Holonomy (unitBraided n) :=
  UnitAction.localModule X n

example (n : b.UnitNormalized) : (UnitAction.localModule X n).hol = UnitAction.loop X n := rfl

example [∀ U V : B, Quiver.IsThin (U ⟶ V)] : S.regularRight.Holonomy k := k.regular

example [∀ U V : B, Quiver.IsThin (U ⟶ V)] (s : Syllepsis b) : M.Holonomy k :=
  M.localOfSyllepsis k s

example [∀ U V : B, Quiver.IsThin (U ⟶ V)] : h.Map t ≌ M.Map N := h.forgetEquivalence t

#print axioms Algebra.regularRight
#print axioms Algebra.unitBraided
#print axioms Algebra.UnitAction.localModule
#print axioms Algebra.RightModule.id
#print axioms Algebra.RightModule.mapCategory
#print axioms Holonomy.viaSource
#print axioms Holonomy.viaTarget
#print axioms Holonomy.fullyFaithful
#print axioms Holonomy.compatible_id_iff
#print axioms Holonomy.id
#print axioms Square.interchange
#print axioms Holonomy.compAround_eq
#print axioms Holonomy.compatible_comp
#print axioms Algebra.Braided.regular
#print axioms localOfSyllepsis
#print axioms Holonomy.forgetEquivalence

end CatLib.TwoCategory.Gray.Tests
