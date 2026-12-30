/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:03:48 +08:00
-/
module

import CatLib.FusionCategory.Dimension.TensorFunctor

/-! # Perron dimensions over independent scalar universes -/

open CategoryTheory Limits MonoidalCategory CatLib
open CatLib.TensorCategory.FrobeniusPerron
noncomputable section

variable {k l : Type*} [Field k] [Field l] {C D : Type*}
    [Category* C] [FusionCategory k C] [Category* D] [FusionCategory l D]
    (F : C ⥤ D) [F.Additive]

-- The comparison maps need neither coherence nor naturality.
example (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (u : F.obj (𝟙_ C) ≅ 𝟙_ D) (X : C) :
    fusionFPDim l (F.obj X) = fusionFPDim k X :=
  fusionFPDim_map_between k l F m u X

-- There is no scalar map assumption on F.
example [F.Monoidal] (X : C) : fusionFPDim l (F.obj X) = fusionFPDim k X :=
  fusionFPDim_monoidal_between k l F X

#print axioms FPdim_map_of_iso
#print axioms FPdim_map_obj
#print axioms fusionFPDim_map_between
#print axioms fusionFPDim_map
#print axioms fusionFPDim_monoidal_between
#print axioms fusionFPDim_monoidal
