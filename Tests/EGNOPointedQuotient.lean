/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:19:19 +08:00
-/
import CatLib.FusionCategory.Pointed.DiagonalQuotient

open CategoryTheory CatLib MonoidalCategory
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

example (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MultifusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (h : IsDominant F) (pt : IsPointedTensorCategory (C := C))
    {U : D} [Simple U] (u : Retract U (𝟙_ D)) :
    letI := BlockMorita.blockFusion k u
    IsGroupTheoreticalFusion k (BlockMorita.Block u u) := by
  let := BlockMorita.blockFusion k u
  exact groupTheoretical_of_pointed k _ (BlockMorita.pointed_of_dominant_pointed k u F h pt)

#print axioms ClosedSimpleClasses.pointed_of_pointed
#print axioms pointed_of_dominant
#print axioms IsDominant.exists_simple_retract_of_semisimple
#print axioms BlockMorita.simple_tensor_of_ambient_retract
#print axioms BlockMorita.pointed_of_dominant_pointed
