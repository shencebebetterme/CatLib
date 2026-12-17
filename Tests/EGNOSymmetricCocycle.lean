/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:09:53 +08:00
-/
import CatLib.HopfAlgebra.SymmetricCocycle

/-! EGNO Lemma 5.10.3, with a vector space in a universe independent of the field. -/

open Coalgebra
open scoped TensorProduct

variable (k V : Type*) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
local notation "S" => SymmetricAlgebra k V

example (u : S ⊗[k] S) (hs : TensorProduct.comm k S S u = u)
    (hcoc : TensorProduct.assoc k S S S ((comul (R := k)).rTensor S u + u ⊗ₜ[k] (1 : S)) =
      (comul (R := k)).lTensor S u + (1 : S) ⊗ₜ[k] u) :
    ∃ w : S, u = comul (R := k) w - w ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] w :=
  SymmetricAlgebra.exists_coboundary_of_symmetric_cocycle k V u hs hcoc

#check SymmetricAlgebra.Cocycle.IsCocycle.doubling
#check SymmetricAlgebra.Cocycle.double_sub_two
#check SymmetricAlgebra.Cocycle.mem_iSup_eigenspace_ne_two
#check SymmetricAlgebra.exists_coboundary_of_symmetric_cocycle

#print axioms SymmetricAlgebra.Cocycle.IsCocycle.doubling
#print axioms SymmetricAlgebra.Cocycle.double_sub_two
#print axioms SymmetricAlgebra.Cocycle.mem_iSup_eigenspace_ne_two
#print axioms SymmetricAlgebra.exists_coboundary_of_symmetric_cocycle
