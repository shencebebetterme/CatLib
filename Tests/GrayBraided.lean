/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:58:52 +08:00
-/
import CatLib.TwoCategory.Gray.Braided.Ordered
import CatLib.TwoCategory.Gray.Braided.Reverse
import CatLib.TwoCategory.Gray.Braided.Adjoint
import CatLib.TwoCategory.Gray.Braided.Compare
import Mathlib.CategoryTheory.Thin
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags

/-! Checks of the braiding, higher coherence and reversal interfaces. -/

namespace CatLib.TwoCategory.Gray.Tests
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
    (b : Braiding G) (X Y Z W : B)

example : Bicategory.Equivalence (G.obj X Y) (G.obj Y X) := b.component X Y

example (f : X ⟶ Z) (g : Y ⟶ W) :
    G.map f g ≫ b.braid.atPair Z W ≅ b.braid.atPair X Y ≫ G.map g f :=
  b.naturality f g

example : b.hex.splitLast X Y Z W = b.hex.splitFirst X Y Z W := b.coherent.right _ _ _ _

example : b.hex.underLast X Y Z W = b.hex.underFirst X Y Z W := b.coherent.left _ _ _ _

example : b.hex.mixedExchange X Y Z W = b.hex.mixedS X Y Z W := b.coherent.mixed _ _ _ _

example : b.yangBaxter X Y Z = b.hex.yangBaxterS X Y Z := b.yangBaxter_eq X Y Z

example : (b.component (G.obj Y Z) X).inv ≅ b.crossing.backward.expandR X Y Z :=
  b.reverseR X Y Z

example (s : Syllepsis b) : s.reverse.braid = b.braid := s.reverse_braid

example (s : Syllepsis b) : s.reverse.mateR X Y Z = b.hex.R X Y Z := s.mateR_eq X Y Z

example (s : Syllepsis b) : b.crossing.backward ≅ b.braid := s.inverseIso

example (c d : CrossingEquivalence G) (h : c.forward = d.forward) :
    Pseudofunctor.StrongTrans.Modification c.backward d.backward := (c.inverseIso d h).hom.as

example (f : X ⟶ Z) (g : Y ⟶ W) :
    Bicategory.mateEquiv (b.component X Y).adj (b.component Z W).adj (b.braid.slide f g).hom =
      (b.crossing.backward.slide g f).inv :=
  Crossing.mate_slide b.crossing f g

example (s : Symmetry b) : (s.component X Y).inv = b.braid.atPair Y X := rfl

example (s : Symmetry b) :
    (Symmetry.ofTriangle s.toSyllepsis (fun U V => (s.component U V).left_triangle)) = s := rfl

example [∀ U V : B, Quiver.IsThin (U ⟶ V)] : b.reverse.reverse = b := b.reverse_reverse

end

section
open Multiplicative

/-- A many-object example with nonidentity 1-cells. -/
example : Symmetry (Ordered.braidingOfComm (P := Multiplicative ℤ) mul_comm) :=
  Ordered.symmetryOfComm _

example : (Ordered.braidingOfComm (P := Multiplicative ℤ) mul_comm).UnitNormalized :=
  Ordered.normalizedOfComm _

example : (Ordered.braidingOfComm (P := Multiplicative ℤ) mul_comm).reverse.reverse =
    Ordered.braidingOfComm mul_comm := Braiding.reverse_reverse _

example {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {x y : P} (h : x * y ≠ y * x) : ¬ Nonempty (Braiding (Ordered.gray P)) :=
  fun hb => h ((Ordered.braiding_iff P).mp hb x y)

end

#print axioms CrossingEquivalence.component
#print axioms CrossingEquivalence.reverse_reverse
#print axioms Crossing.squareR
#print axioms Crossing.squareS
#print axioms Crossing.Hexagons.splitFirst
#print axioms Crossing.Hexagons.underFirst
#print axioms Crossing.Hexagons.mixedExchange
#print axioms Braiding.naturality
#print axioms Braiding.yangBaxter
#print axioms Braiding.yangBaxter_eq
#print axioms Crossing.Cancellation.cancelR
#print axioms Crossing.Cancellation.cancelS
#print axioms Syllepsis.reverse
#print axioms triple_iff_triangle
#print axioms Symmetry.component
#print axioms Symmetry.ofTriangle
#print axioms Crossing.mate_iff_cancel
#print axioms Crossing.mate_slide
#print axioms CrossingEquivalence.comparison
#print axioms CrossingEquivalence.comparison_iff
#print axioms CrossingEquivalence.existsUnique_comparison
#print axioms CrossingEquivalence.inverseIso
#print axioms Syllepsis.inverseIso
#print axioms Crossing.mate_naturality
#print axioms Crossing.inverseCell_iff
#print axioms Braiding.mateR_iff
#print axioms Braiding.mateS_iff
#print axioms Braiding.mateR_natural
#print axioms Braiding.mateS_natural
#print axioms Syllepsis.mateR_eq
#print axioms Syllepsis.mateS_eq
#print axioms Braiding.reverseR
#print axioms Braiding.reverseS
#print axioms Braiding.reverse
#print axioms Braiding.reverse_reverse
#print axioms Ordered.braidingOfComm
#print axioms Ordered.symmetryOfComm
#print axioms Ordered.normalizedOfComm
#print axioms Ordered.braiding_iff

end CatLib.TwoCategory.Gray.Tests
