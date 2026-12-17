/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:07:47 +08:00
-/
import CatLib.FusionCategory.Symmetric.TrivializingAlgebra

open CategoryTheory CatLib
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

example (pos : IsPositiveSymmetric C) :
    ∃ (A : C) (_ : MonObj A) (et : IsConnectedEtaleAlgebraObject ℂ A),
      TrivializesByFreeModules ℂ A et := pos.exists_trivializingAlgebra

#print axioms IsTannakian.exists_trivializingAlgebra
#print axioms IsPositiveSymmetric.exists_trivializingAlgebra
