/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:13:00 +08:00
-/
import CatLib.FusionCategory.MugerCentralizer

open CategoryTheory CatLib
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ObjectProperty C)

example (X : C) : (centralizerClasses k S).property X ↔ ∀ Y, S Y → Centralizes X Y := by
  rw [centralizerClasses_property]
  rfl

-- The same inclusion carries the inherited braiding and the underlying fully faithful functor.
example : (centralizerClasses k S).property.ι.Braided := inferInstance
example : (centralizerClasses k S).property.ι.FullyFaithful := (centralizerClasses k S).property.fullyFaithfulι
example : SymmetricCategory (MugerCenter C) := inferInstance
example : SymmetricCategory (centralizerClasses k (⊤ : ObjectProperty C)).Category := inferInstance

#print axioms CatLib.centralizerBraidedFusionCategory
#print axioms CatLib.centralizerClasses_property
