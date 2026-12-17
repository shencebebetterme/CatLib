/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:23:06 +08:00
-/
import CatLib.HopfAlgebra.Weak.Ordinary

/-! EGNO Exercise 7.23.2(ii). The comparison preserves the given structure maps.
The zero algebra is excluded precisely when recovering a unital counit. -/

open CatLib Coalgebra

variable {k A : Type*} [Field k] [Ring A]

example [HopfAlgebra k A] : IsWeakHopfAlgebra k A (HopfAlgebra.antipode k) :=
  IsWeakHopfAlgebra.ofHopfAlgebra k A

variable [Algebra k A] [Coalgebra k A] (S : A →ₗ[k] A) (h : IsWeakHopfAlgebra k A S)

include h in
example : comul (R := k) (1 : A) = 1 ↔
    ∀ x y : A, counit (R := k) (x * y) = counit x * counit y :=
  h.1.comul_one_iff_counit_mul

example [Nontrivial A] (hu : comul (R := k) (1 : A) = 1) :
    (h.toHopfAlgebra hu).antipode = S := rfl

#print axioms CatLib.IsWeakBialgebra.ofBialgebra
#print axioms CatLib.IsWeakBialgebra.comul_one_iff_counit_mul
#print axioms CatLib.IsWeakBialgebra.counit_one_of_comul_one
#print axioms CatLib.IsWeakBialgebra.toBialgebra
#print axioms CatLib.IsWeakAntipode.ofHopfAlgebra
#print axioms CatLib.IsWeakHopfAlgebra.ofHopfAlgebra
#print axioms CatLib.IsWeakHopfAlgebra.toHopfAlgebra
