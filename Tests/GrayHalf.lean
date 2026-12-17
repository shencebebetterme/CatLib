/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:13:45 +08:00
-/
import CatLib.TwoCategory.Gray.Braided.Half
import CatLib.TwoCategory.Gray.Braided.Ordered
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags

/-! Tests of the center's objects, hom categories and the ambient braiding lift. -/

namespace CatLib.TwoCategory.Gray.Tests
open CategoryTheory

section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
    (b : Braiding G) (X Y Z W : B)

example : Pseudofunctor.StrongTrans (G.tensoringLeft X).toPseudofunctor
    (G.tensoringRight X).toPseudofunctor := (b.half X).crossing

example (g : Y ⟶ Z) :
    ((b.half X).crossing.naturality g) = b.braid.slide (𝟙 X) g := rfl

example : (b.half X).expand Y Z = b.hex.R X Y Z := rfl

example (h : b.UnitNormalized) : (b.central X).half.UnitNormalized := b.half_normalized h X

example (C : CenterObject G) :
    HalfCrossing.splitLast (c := C.half.crossing) C.half.expand Y Z W =
      HalfCrossing.splitFirst (c := C.half.crossing) C.half.expand Y Z W :=
  C.half.tetrahedron Y Z W

example (f : X ⟶ Y) : (b.centralHom f).app Z = b.braid.slide f (𝟙 Z) := rfl

example (f : X ⟶ Y) (g : Z ⟶ W) :
    (b.centralHom f).slide g = b.braid.slide f g := rfl

example {f g : X ⟶ Y} (η : f ⟶ g) : ((b.centralFunctor X Y).map η).cell = η := rfl

example {f g : X ⟶ Y} (η : b.centralHom f ⟶ b.centralHom g) :
    b.centralChange η.cell = η := CenterObject.Change.ext rfl

example : (b.centralFunctor X Y).FullyFaithful := b.centralFullyFaithful X Y

example (C D : CenterObject G) : (CenterObject.forget C D).Faithful := inferInstance

end

open Multiplicative

example : ((Ordered.braidingOfComm (P := Multiplicative ℤ) mul_comm).central
    ⟨ofAdd 7⟩).obj.as = ofAdd 7 := rfl

#print axioms Crossing.restrict
#print axioms HalfCrossing.square
#print axioms HalfCrossing.splitLast
#print axioms HalfCrossing.splitFirst
#print axioms Braiding.half
#print axioms Braiding.central
#print axioms Braiding.half_normalized
#print axioms Crossing.slide_comp
#print axioms CenterObject.Hom.app
#print axioms CenterObject.Change.comp
#print axioms CenterObject.homCategory
#print axioms CenterObject.forget
#print axioms Braiding.centralHom
#print axioms Braiding.centralChange
#print axioms Braiding.centralFunctor
#print axioms Braiding.centralFullyFaithful
#print axioms Braiding.central_forget

end CatLib.TwoCategory.Gray.Tests
