/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:09 +08:00
-/
module

import CatLib.TensorCategory.Module.HochschildSeparable
import CatLib.CategoryTheory.Homological.AugmentedHochschild

open CategoryTheory Limits CatLib
open CatLib.InternalHochschild

-- Apply EGNO's Frobenius formulation to an ordinary associative algebra.
example (k A : Type) [Field k] [Ring A] [Algebra k A] :
    let B := AugmentedHochschild.algebraObject k A
    ∀ [ComonObj B.X], IsFrobeniusAlgebraObject B.X →
      IsIso (ComonObj.comul (X := B.X) ≫ MonObj.mul (X := B.X)) →
      ∀ n, IsZero ((complex B k (Bimod.regular B)).homology (n+1)) := by
  intro B _ h i n
  exact isZero_homology_of_frobenius B k (Bimod.regular B) h n

#check MonadBar.contractingHomotopy
#check exists_primitive_of_separable
#check exactAt_of_separable
#check isZero_homology_of_separable
#check isZero_homology_of_frobenius

#print axioms MonadBar.contractingHomotopy
#print axioms isZero_homology_of_separable
#print axioms isZero_homology_of_frobenius
