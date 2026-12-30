/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:24:54 +08:00
-/
module

import CatLib.CategoryTheory.Semisimple.EssentialImage
import CatLib.FusionCategory.EssentialImage

/-! # Simple constituents detect the essential image -/

open CategoryTheory Limits CatLib

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian D]
  (F : C ⥤ D) (ff : F.FullyFaithful) {Y Z : D}

example [IsIdempotentComplete C] [Simple Z] (s : IsFiniteSemisimple Y) (hy : F.essImage Y)
    (f : Z ⟶ Y) (hf : f ≠ 0) : F.essImage Z :=
  s.simple_mem_essImage ff hy hf

example [Preadditive C] [HasFiniteBiproducts C] [IsIdempotentComplete C] [F.Additive]
    (s : IsFiniteSemisimple Y) :
    F.essImage Y ↔ ∀ T : D, Simple T → (∃ f : T ⟶ Y, f ≠ 0) → F.essImage T :=
  s.mem_essImage_iff_simple_lifts ff
end

section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) (ff : F.FullyFaithful)

example (X : C) : Simple (F.obj X) ↔ Simple X :=
  ⟨fun _ => FusionImage.reflect_simple k F ff X,fun _ => FusionImage.simple k F ff X⟩

example [IsAlgClosed k] [F.Additive] [F.Monoidal] (Y : D) :
    (FusionImage.classes k F ff).property Y ↔ F.essImage Y :=
  FusionImage.property k F ff Y
end

#print axioms IsFiniteSemisimple.simple_mem_essImage
#print axioms IsFiniteSemisimple.mem_essImage_of_simple_lifts
#print axioms IsFiniteSemisimple.mem_essImage_iff_simple_lifts
#print axioms essSurj_of_simple_lifts
#print axioms FusionImage.simple
#print axioms FusionImage.reflect_simple
#print axioms FusionImage.constituent
#print axioms FusionImage.property
#print axioms FusionImage.fpDim
