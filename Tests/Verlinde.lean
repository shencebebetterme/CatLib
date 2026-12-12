import CatLib.TQFT.Verlinde
import CatLib.TQFT.SeparatingSewing
import CatLib.TQFT.HandleSewing

/-! The three-point sphere, torus and two cuts of the genus-two surface. -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor CatLib.FusionCenter
open scoped Classical
noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)

example (X Y Z : C) :
    Module.finrank k (block k C 0 [X, Y, (Zᘁ : C)]) = fusionMultiplicity k X Y Z :=
  sphereThree_finrank k (handle k C) X Y Z

example :
    (∑ i : SimpleClass C, Module.finrank k (block k C 1 [i.rep, (i.repᘁ : C)])) =
      ∑ i : SimpleClass C, Module.finrank k (block k C 1 [(i.repᘁ : C)]) *
        Module.finrank k (block k C 1 [i.rep]) :=
  (handleSewing_finrank k C 1 []).symm.trans (separating_finrank k 1 1 [] [])

include hm
example : (Module.finrank k (block k C 1 []) : k) = Fintype.card (SimpleClass C) := by
  simpa using closed_finrank k r hm 1

example : (Module.finrank k (block k C 2 []) : k) =
    ∑ a : SimpleClass C, (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) /
      ribbonSimpleDimensionOver k r a ^ 2 := by
  simpa using closed_finrank k r hm 2

#print axioms wordAppendIso
#print axioms block_finite
#print axioms hopfCharacter_expansion
#print axioms finrank_hom_simple_of_characters
#print axioms finrank_invariants_of_characters
#print axioms GrothendieckRing.of_prepend
#print axioms handle_class
#print axioms sMatrix_mul_fusionMatrix
#print axioms handle_character
#print axioms handle_diagonalization
#print axioms block_finrank
#print axioms closed_finrank
#print axioms surfaceS_vacuum_ne_zero
#print axioms verlinde
