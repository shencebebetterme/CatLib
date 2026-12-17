/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:29:51 +08:00
-/
import CatLib.TwoCategory.Gray.Braided.LoopUnit

/-! Symmetric loops with no normalized-unit assumption. -/
namespace CatLib.TwoCategory.Gray.Tests
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section
variable {B D : Type*} [Bicategory B] [Bicategory D] {F H : B ⥤ᵖ D}
    (t : F ⟶ H) (X : B) (v : F.obj X ⟶ H.obj X) (j : t.app X ≅ v)

example : (Loop.replaceAt t X v j).app X = v :=
  Loop.replaceAt_app t X v j

example : Iso (C := F ⟶ H) t (Loop.replaceAt t X v j) :=
  Loop.replaceAtIso t X v j

end

noncomputable section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
    (b : Braiding G)

example : (b.component G.unit G.unit).hom ≅ 𝟙 (G.obj G.unit G.unit) := b.unitIso

example : SymmetricCategory (EndMonoidal G.unit) := b.symmetricLoopsOfBraiding

example : b.symmetricLoopsOfBraiding.toBraidedCategory = G.braided := rfl

include b in
example (f g : EndMonoidal G.unit) :
    letI := G.braided
    (BraidedCategory.braiding f g).hom ≫ (BraidedCategory.braiding g f).hom = 𝟙 (f ≫ g) :=
  b.loop_symmetry_of_braiding f g

end

#print axioms Loop.idempotentEquivalence
#print axioms Loop.replace
#print axioms Loop.replaceAt_app
#print axioms Loop.replaceIso
#print axioms Loop.replaceAtIso
#print axioms Braiding.unitIdempotent
#print axioms Braiding.unitIso
#print axioms Braiding.normalizedCrossing
#print axioms Braiding.normalizedCrossing_unit
#print axioms Braiding.loop_symmetry_of_braiding
#print axioms Braiding.symmetricLoopsOfBraiding
#print axioms Braiding.symmetricLoopsOfBraiding_braided

end CatLib.TwoCategory.Gray.Tests
