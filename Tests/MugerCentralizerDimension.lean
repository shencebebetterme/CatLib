/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:50:34 +08:00
-/
import CatLib.FusionCategory.Dimension.CentralizerFormula

open CategoryTheory CatLib
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (D : ClosedSimpleClasses k C)

-- The ambient Müger center supplies the correction factor for every D.
example : D.fpDim * D.centralizer.fpDim =
    fusionGlobalFPDim (C := C) k * (D ⊓ (⊤ : ClosedSimpleClasses k C).centralizer).fpDim :=
  D.fpDim_mul_centralizer

-- Ambient nondegeneracy suffices even for a degenerate D.
example (h : IsMugerNondegenerate C) :
    D.fpDim * D.centralizer.fpDim = fusionGlobalFPDim (C := C) k :=
  D.fpDim_mul_centralizer_of_ambient_nondegenerate h

#print axioms CatLib.FusionCenter.fpDim_mul_restrictionWeight
#print axioms CatLib.ClosedSimpleClasses.fpDim_mul_centralizer_of_ambient_nondegenerate
#print axioms CatLib.ClosedSimpleClasses.fpDim_mul_centralizer
