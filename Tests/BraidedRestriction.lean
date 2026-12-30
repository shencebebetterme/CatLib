/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:06:39 +08:00
-/
import CatLib.FusionCategory.SubcategoryRestriction

/-! # Restriction of braided tensor embeddings and equivalences -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {k : Type*} [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
  [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]
  [Preadditive B] [Preadditive C] [Preadditive D] [Linear k B] [Linear k C] [Linear k D]
  (i : LinearBraidedEmbedding k B D) [i.F.essImage.IsMonoidal]
  (j : LinearBraidedEmbedding k C D) (h : ∀ X, i.F.essImage (j.F.obj X))

example : ∃ F : LinearBraidedEmbedding k C B,
    ∃ u : F.F ⋙ i.F ≅ j.F, u.hom.IsMonoidal :=
  ⟨i.factorThrough j h,i.factorThroughIso j h,inferInstance⟩

end

section
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
  (e : LinearBraidedEquivalence k C D)

example (X : (invertibles k C).Category) :
    (e.pointedPart.equiv.functor.obj X).obj = e.equiv.functor.obj X.obj := rfl

example (X : (invertibles k C).centralizer.Category) :
    (e.pointedCentralizer.equiv.functor.obj X).obj = e.equiv.functor.obj X.obj := rfl

end

#print axioms LinearBraidedEmbedding.factorThroughIso_monoidal
#print axioms LinearBraidedEquivalence.pointedPart
#print axioms LinearBraidedEquivalence.pointedCentralizer
