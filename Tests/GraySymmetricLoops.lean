/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:27:10 +08:00
-/
import CatLib.TwoCategory.Gray.Braided.Loops
import CatLib.TwoCategory.Gray.Braided.Ordered
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags

/-! The symmetric structure on loops uses the original Eckmann–Hilton braiding. -/

namespace CatLib.TwoCategory.Gray.Tests
open CategoryTheory

section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
    (b : Braiding G) (h : b.UnitNormalized)

example : SymmetricCategory (EndMonoidal G.unit) := b.symmetricLoops h

example (c : Crossing G) (e : c.atPair G.unit G.unit = 𝟙 (G.obj G.unit G.unit)) :
    SymmetricCategory (EndMonoidal G.unit) := c.symmetricLoops e

example : (b.symmetricLoops h).toBraidedCategory = G.braided := rfl

include h in
example (f g : G.unit ⟶ G.unit) :
    (G.unitTensor.crossing f g).hom ≫ (G.unitTensor.crossing g f).hom = 𝟙 (f ≫ g) :=
  b.loop_symmetry h f g

include h in
example (f g : EndMonoidal G.unit) :
    letI := G.braided
    (BraidedCategory.braiding f g).hom = (BraidedCategory.braiding g f).inv := by
  let _ := b.symmetricLoops h
  exact SymmetricCategory.braiding_swap_eq_inv_braiding g f

end

open Multiplicative

example : SymmetricCategory (EndMonoidal (Ordered.gray (Multiplicative ℤ)).unit) :=
  (Ordered.braidingOfComm mul_comm).symmetricLoops (Ordered.normalizedOfComm mul_comm)

#print axioms Loop.straight_natural
#print axioms Loop.straight_comp
#print axioms Square.flip
#print axioms Unital.symmetry_of_square
#print axioms interchange_map
#print axioms Crossing.exchange_natural
#print axioms Crossing.exchange_comp
#print axioms Crossing.exchange_square
#print axioms Crossing.loop_symmetry
#print axioms Crossing.symmetricLoops
#print axioms Braiding.unit_unit
#print axioms Braiding.loop_symmetry
#print axioms Braiding.symmetricLoops
#print axioms Braiding.symmetricLoops_braided

end CatLib.TwoCategory.Gray.Tests
