/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:25:20 +08:00
-/
import CatLib.TensorCategory.Module.HochschildFaces

open CatLib CategoryTheory MonoidalCategory

#check MonadBar.differential_sq
#check InternalHochschild.complex
#check InternalHochschild.differential_eq

-- In particular the coefficient object can be the regular internal bimodule.
example {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)
    (k : Type*) [CommRing k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    CochainComplex (ModuleCat k) ℕ :=
  InternalHochschild.complex A k (Bimod.regular A)

#print axioms MonadBar.differential_sq
#print axioms InternalHochschild.complex
#print axioms InternalHochschild.differential_eq
