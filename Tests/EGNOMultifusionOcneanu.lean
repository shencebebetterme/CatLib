/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:45:13 +08:00
-/
module

import CatLib.TensorCategory.Module.MultifusionOcneanu

open CategoryTheory Limits CatLib.InternalHochschild

-- No Deligne product, internal algebra or separability witness is an input.
universe u
example (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [CatLib.MultifusionCategory k C] (n : ℕ) :
    IsZero ((multifusionTensorComplex k C).homology (n+1)) :=
  ocneanu_multifusion k C (Nat.zero_lt_succ n)

#check multifusionBoundaryLaws
#check multifusionTensorComplex
#check ocneanu_multifusion

#print axioms multifusionBoundaryLaws
#print axioms ocneanu_multifusion
